import YangMillsUniqueness.Geometry.CocycleGaugeReferenceDerivative
import YangMillsUniqueness.Geometry.CocycleGaugeL2Multiplication
import YangMillsUniqueness.Gauge.InverseAffineGaugeNative

/-! The SAME global proper H1 gauge gives an actual global inverse
affine action on ambient L2 connection deviations. Native total
potentials are exactly the existing rough local inverse gauge action. -/
namespace YangMillsUniqueness.Geometry.CocycleInverseAffineGaugeAction
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => Index G c
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "coefficient" => CompactBundleL2Space.localValue (rank := rank) (E := AmbientFiber)
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c
local notation "reference" => CocycleGaugeReferenceDerivative.reference G c
abbrev OneForm := CompactBundleL2Space.Space (rank := rank) (E := AmbientFiber)

/-- The derivative is literally the SAME constructed global reference
derivative, never a separately supplied or assumed field. -/
def deviation (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) : OneForm G c :=
  CocycleGaugeL2Multiplication.transform G c false S a-
    CocycleGaugeL2Multiplication.transform G c true S (CocycleGaugeReferenceDerivative.atlas G c S)

theorem deviation_localValue (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) (i : J) :
    coefficient i (deviation G c S a)=InverseAffineGaugeNative.value (localGauge S i)
      (CocycleGaugeReferenceDerivative.native G c S i) (coefficient i a) := by
  rw [deviation,map_sub,CocycleGaugeL2Multiplication.transform_localValue,
    CocycleGaugeL2Multiplication.transform_localValue]
  rfl

theorem total_potential (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) (i : J) :
    reference i+coefficient i (deviation G c S a)=
      OpenGaugeConnectionPreimage.connection (localGauge S i).value.val (localGauge S i).derivative
        ((localGauge S i).value.property.mono fun _ hx => G.orthogonal _ hx) (reference i+coefficient i a) := by
  rw [deviation_localValue]
  exact InverseAffineGaugeNative.total_potential (localGauge S i) (reference i) (coefficient i a)

theorem norm_deviation_le (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) :
    ‖deviation G c S a‖≤‖a‖+‖CocycleGaugeReferenceDerivative.atlas G c S‖ :=
  (norm_sub_le _ _).trans_eq (by rw [CocycleGaugeL2Multiplication.norm_transform,CocycleGaugeL2Multiplication.norm_transform])

theorem continuous_deviation (S : CocycleProperH1Gauge.Space G c) : Continuous (deviation G c S) :=
  (CocycleGaugeL2Multiplication.continuous_transform G c false S).sub continuous_const

def physicalDeviation (a : Coefficient G c) : OneForm G c := ((CocycleIntrinsicL2Space.equivalence G c).symm a).val

/-- For the actual geometric weak-flow coefficient, the global action
localizes exactly to MetricRoughGaugeLocalEquation.localConnection. -/
theorem physical_total_potential (S : CocycleProperH1Gauge.Space G c) (a : Coefficient G c) (i : J) :
    reference i+coefficient i (deviation G c S (physicalDeviation G c a))=
      MetricRoughGaugeLocalEquation.localConnection G c i (localGauge S i).value.val (localGauge S i).derivative
        (localGauge S i).value.property a :=
  total_potential G c S (physicalDeviation G c a) i

end
end YangMillsUniqueness.Geometry.CocycleInverseAffineGaugeAction
