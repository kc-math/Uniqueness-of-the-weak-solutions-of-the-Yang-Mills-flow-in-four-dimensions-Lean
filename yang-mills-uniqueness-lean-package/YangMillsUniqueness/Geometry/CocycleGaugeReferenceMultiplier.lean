import YangMillsUniqueness.Geometry.CocycleGaugeReferenceDerivative
import YangMillsUniqueness.Geometry.CompactReferenceWeakH1

/-! The actual compact reference coefficient acts as a bounded LINEAR
operator on ambient matrix L2 zero-forms. In particular its bound applies
to differences, without a fixed additive error from the reference. -/
namespace YangMillsUniqueness.Geometry.CocycleGaugeReferenceMultiplier
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def lift {rank : ℕ} (A : Fin 4→MatrixFiber rank→L[ℝ] MatrixFiber rank) :
    MatrixFiber rank→L[ℝ] CoefficientFiber rank :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4=>MatrixFiber rank)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi A)

@[simp] theorem lift_apply {rank : ℕ} (A : Fin 4→MatrixFiber rank→L[ℝ] MatrixFiber rank)
    (q : MatrixFiber rank) (a : Fin 4) : lift A q a=A a q := rfl

theorem continuous_lift {rank : ℕ} : Continuous (lift (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro q
  change Continuous (fun A : Fin 4→MatrixFiber rank→L[ℝ] MatrixFiber rank=>
    WithLp.toLp 2 (fun a=>A a q))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a=>
    (continuous_apply a).clm_apply continuous_const)

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => Index G c
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "datum" => CocycleCanonicalFrames.frameData G c
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c

def window (i : J) : NonlinearChartMeasure.Window :=
  CompactReferenceWeakH1.window (frames i) (centers i) (patches i) (CompactBundleCover.pointPatch_frame i.val)

def field (i : J) (y : Domain) : MatrixFiber rank→L[ℝ] CoefficientFiber rank :=
  lift (CompactReferenceWeakH1.coefficients (frames i) (centers i) y)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem field_continuousOn (i : J) : ContinuousOn (field G c i) (window G c i).chart.source :=
  continuous_lift.comp_continuousOn (CompactReferenceWeakH1.coefficients_continuousOn (frames i) (centers i))

/-- A finite constant from the actual reference field on the actual
fixed canonical compact patch; no multiplier estimate is assumed. -/
def bound (i : J) : ℝ := CompactChartOperator.bound (window G c i) (field G c i)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem bound_nonneg (i : J) : 0≤bound G c i := CompactChartOperator.bound_nonneg _ _

def operator (i : J) : Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U)→L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) :=
  CompactChartOperator.multiplyL (window G c i) (field G c i) (field_continuousOn G c i) 2

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem operator_ae (i : J) (q : Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U)) :
    ∀ᵐ y ∂domainMeasure (patches i).U,∀ a : Fin 4,operator G c i q y a=
      BundleFiniteCurvatureConnection.reference G datum i y a*q y-
        q y*BundleFiniteCurvatureConnection.reference G datum i y a := by
  filter_upwards [CompactChartOperator.multiply_ae (window G c i) (field G c i)
    (field_continuousOn G c i) 2 q,ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  intro a
  change operator G c i q y=field G c i y (q y) at he
  rw [he]
  change CompactReferenceWeakH1.coefficients (frames i) (centers i) y a (q y)=_
  exact PrincipalReferenceCoefficients.coefficient_action datum
    (CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber))
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := AmbientFiber)) i (centers i)
    (BundleFiniteCurvatureConnection.compact_reference_domain i ((patches i).patch_compact hy)) a (q y)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem norm_operator_le (i : J) (q : Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U)) :
    ‖operator G c i q‖≤bound G c i*‖q‖ :=
  CompactChartOperator.norm_multiply_le (window G c i) (field G c i) (field_continuousOn G c i) 2 q

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
theorem native_eq (S : CocycleProperH1Gauge.Space G c) (i : J) :
    CocycleGaugeReferenceDerivative.native G c S i=
      (localGauge S i).derivative+operator G c i (localGauge S i).value.val := by
  apply Lp.ext
  filter_upwards [CocycleGaugeReferenceDerivative.native_ae G c S i,
    operator_ae G c i (localGauge S i).value.val,
    Lp.coeFn_add (localGauge S i).derivative (operator G c i (localGauge S i).value.val)] with y hn ho hs
  apply PiLp.ext
  intro a
  rw [hs]
  change _=(localGauge S i).derivative y a+operator G c i (localGauge S i).value.val y a
  rw [hn a,ho a]
  abel

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
theorem derivative_difference (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    (localGauge S i).derivative-(localGauge R i).derivative=
      (CocycleGaugeReferenceDerivative.native G c S i-CocycleGaugeReferenceDerivative.native G c R i)-
        operator G c i ((localGauge S i).value.val-(localGauge R i).value.val) := by
  rw [native_eq,native_eq,map_sub]
  abel

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
theorem norm_derivative_difference_le (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    ‖(localGauge S i).derivative-(localGauge R i).derivative‖≤
      ‖CocycleGaugeReferenceDerivative.native G c S i-CocycleGaugeReferenceDerivative.native G c R i‖+
        bound G c i*‖(localGauge S i).value.val-(localGauge R i).value.val‖ := by
  rw [derivative_difference]
  exact (norm_sub_le _ _).trans (add_le_add_right (norm_operator_le G c i _) _)

local notation "orthogonal" => CompactPrincipalReference.orthogonal_changes G datum

theorem intrinsic_localValue (S : CocycleProperH1Gauge.Space G c) (i : J) :
    CompactBundleIntrinsicL2Space.localValue orthogonal i
      (CocycleGaugeReferenceDerivative.intrinsic G c S)=CocycleGaugeReferenceDerivative.native G c S i := by
  rw [CompactBundleIntrinsicL2Space.localValue_eq]
  change CompactBundleL2Space.localValue i
    ((CompactBundleIntrinsicL2Space.equivalence orthogonal).symm
      ((CompactBundleIntrinsicL2Space.equivalence orthogonal) (CocycleGaugeReferenceDerivative.atlas G c S)))=_
  rw [(CompactBundleIntrinsicL2Space.equivalence orthogonal).symm_apply_apply]
  rfl

theorem norm_derivative_difference_le_intrinsic (S R : CocycleProperH1Gauge.Space G c) (i : J) :
    ‖(localGauge S i).derivative-(localGauge R i).derivative‖≤
      (Real.sqrt (CompactBundleIntrinsicL2Space.data orthogonal).lower)⁻¹*
        ‖CocycleGaugeReferenceDerivative.intrinsic G c S-CocycleGaugeReferenceDerivative.intrinsic G c R‖+
      bound G c i*‖(localGauge S i).value.val-(localGauge R i).value.val‖ := by
  have h := CompactBundleIntrinsicL2Space.norm_localValue_le orthogonal i
    (CocycleGaugeReferenceDerivative.intrinsic G c S-CocycleGaugeReferenceDerivative.intrinsic G c R)
  rw [map_sub,intrinsic_localValue,intrinsic_localValue] at h
  exact (norm_derivative_difference_le G c S R i).trans (add_le_add_left h _)

end
end YangMillsUniqueness.Geometry.CocycleGaugeReferenceMultiplier
