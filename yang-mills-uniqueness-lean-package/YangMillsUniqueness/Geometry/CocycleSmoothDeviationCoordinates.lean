import YangMillsUniqueness.Geometry.CocycleInverseAffineGaugeAction

/-! The actual global smooth Lie one-form embedding has its literal
native coefficients. Adding the actual reference yields the total
potential used to localize the original global gauge identity. -/
namespace YangMillsUniqueness.Geometry.CocycleSmoothDeviationCoordinates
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
local notation "datum" => CocycleCanonicalFrames.frameData G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "coefficient" => CompactBundleL2Space.localValue (rank := rank) (E := AmbientFiber)

def ambient (ψ : Test G c) : CocycleInverseAffineGaugeAction.OneForm G c :=
  CocycleInverseAffineGaugeAction.physicalDeviation G c (testEmbedding G c ψ)

def image (ψ : Test G c) (i : J) : MatrixConnection rank := fun y a =>
  BundleFiniteCurvatureConnection.reference G datum i y a+
    BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y a

omit [T2Space M] in
theorem native_ae (ψ : Test G c) (i : J) :
    coefficient i (ambient G c ψ)=ᵐ[domainMeasure (patches i).U]
      SmoothLieBundleTest.array G ψ i := by
  unfold ambient CocycleInverseAffineGaugeAction.physicalDeviation testEmbedding
    CocycleIntrinsicL2Space.h1Coefficient
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  exact SmoothLieBundleTest.localGraph_value_ae G ψ i

theorem total_ae (ψ : Test G c) (i : J) :
    CocycleGaugeReferenceDerivative.reference G c i+coefficient i (ambient G c ψ)
      =ᵐ[domainMeasure (patches i).U] SmoothConnectionGauge.valueField (image G c ψ i) := by
  filter_upwards [Lp.coeFn_add (CocycleGaugeReferenceDerivative.reference G c i)
      (coefficient i (ambient G c ψ)),
    BundleFiniteCurvatureConnection.referenceLp_ae G datum i,native_ae G c ψ i] with y ha hr hψ
  rw [ha]
  apply PiLp.ext
  intro a
  change CocycleGaugeReferenceDerivative.reference G c i y a+
    coefficient i (ambient G c ψ) y a=image G c ψ i y a
  change CocycleGaugeReferenceDerivative.reference G c i y=_ at hr
  rw [hr,hψ]
  rfl

end
end YangMillsUniqueness.Geometry.CocycleSmoothDeviationCoordinates
