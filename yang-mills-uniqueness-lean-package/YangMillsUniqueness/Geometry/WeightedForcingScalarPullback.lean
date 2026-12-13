import YangMillsUniqueness.Geometry.LocalizedNormalizedForcingBound
import YangMillsUniqueness.Geometry.NormalizedOneFormMetricOperator
import YangMillsUniqueness.Spatial.SmoothBallMultiplier

/-! The same physical scalar cutoff commutes with the actual normalized
one-form metric pullback. The compact normalized forcing is exactly the
zero extension of the pullback of the physically localized forcing. -/

namespace YangMillsUniqueness.Geometry.WeightedForcingScalarPullback
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b a : Domain} {r : ℝ}
  (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d

theorem weightedPull_field_ae
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    NormalizedOneFormMetricOperator.weightedPull d Q =ᵐ[(w).sourceMeasure]
      fun y => NormalizedOneFormMetricOperator.field q y
        (C2ChartOneForm.valueL w (NormalizedChartTransitionWindow.window_image d)
          2 (by norm_num) Q y) :=
  CompactChartOperator.multiplyL_ae (w).toWindow
    (NormalizedOneFormMetricOperator.field q)
    (NormalizedOneFormMetricOperator.field_continuous d) 2 _

variable (φ : ContDiffBump a) {ψ : Domain → ℝ}
  (hψ : ∀ y∈(NormalizedChartTransitionWindow.window d).U, ψ y=φ ((NormalizedChartTransitionWindow.window d).chart y))

include hψ in
theorem weightedPull_multiply_ae
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    NormalizedOneFormMetricOperator.weightedPull d
        (SmoothBallMultiplier.multiply b r φ φ.continuous Q) =ᵐ[(w).sourceMeasure]
      fun y => ψ y • NormalizedOneFormMetricOperator.weightedPull d Q y := by
  filter_upwards [weightedPull_field_ae d (SmoothBallMultiplier.multiply b r φ φ.continuous Q),
    weightedPull_field_ae d Q,
    C2ChartOneForm.valueL_ae w (NormalizedChartTransitionWindow.window_image d)
      2 (by norm_num) (SmoothBallMultiplier.multiply b r φ φ.continuous Q),
    C2ChartOneForm.valueL_ae w (NormalizedChartTransitionWindow.window_image d)
      2 (by norm_num) Q,
    (NonlinearChartRestriction.quasiFrom (w).toWindow
      (NonlinearChartSobolev.image_measure_le (w).toWindow
        (NormalizedChartTransitionWindow.window_image d))).ae
      (SmoothBallMultiplier.multiply_ae b r φ φ.continuous Q),
    ae_restrict_mem (w).open_patch.measurableSet] with y hm hQ hp hpQ hφ hy
  rw [hm,hQ,hp,hpQ,hφ,NonlinearChartMeasure.point_eq _ ((w).patch_source hy),hψ y hy]
  change NormalizedOneFormMetricOperator.field q y
    (NonlinearChartDifferential.actionL (fderiv ℝ (w).chart y)
      (φ ((w).chart y) • Q ((w).chart y))) =
    φ ((w).chart y) • NormalizedOneFormMetricOperator.field q y
      (NonlinearChartDifferential.actionL (fderiv ℝ (w).chart y) (Q ((w).chart y)))
  rw [map_smul,map_smul]

variable (hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
  (hψU : tsupport ψ⊆(NormalizedChartTransitionWindow.window d).U)
  (hψbound : ∀ y∈(NormalizedChartTransitionWindow.window d).U, ‖ψ y‖≤1)

include hψ hψU in
theorem localizedOperator_eq_extension
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    LocalizedNormalizedForcingBound.localizedOperator d hψsmooth hψbound
      (NormalizedOneFormMetricOperator.weightedPull d Q) =
    LpZeroExtensionLinear.map volume (w).U (w).open_patch.measurableSet 2
      (NormalizedOneFormMetricOperator.weightedPull d
        (SmoothBallMultiplier.multiply b r φ φ.continuous Q)) := by
  apply Lp.ext
  have hp := (ae_restrict_iff' (w).open_patch.measurableSet).mp
    (weightedPull_multiply_ae d φ hψ Q)
  filter_upwards [LocalizedNormalizedForcingBound.localizedOperator_ae d
      hψsmooth hψU hψbound (NormalizedOneFormMetricOperator.weightedPull d Q),
    LpZeroExtensionLinear.map_ae volume (w).U (w).open_patch.measurableSet 2
      (NormalizedOneFormMetricOperator.weightedPull d
        (SmoothBallMultiplier.multiply b r φ φ.continuous Q)),hp] with y hl he hp
  rw [hl,he]
  by_cases hy : y∈(w).U
  · rw [indicator_of_mem hy _,hp hy]
  · rw [indicator_of_notMem hy,
      image_eq_zero_of_notMem_tsupport (fun ht => hy (hψU ht)),zero_smul]

include hψ hψU in
theorem norm_localizedOperator_le
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    ‖LocalizedNormalizedForcingBound.localizedOperator d hψsmooth hψbound
      (NormalizedOneFormMetricOperator.weightedPull d Q)‖ ≤
    ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d‖ *
      ‖SmoothBallMultiplier.multiply b r φ φ.continuous Q‖ := by
  rw [localizedOperator_eq_extension d φ hψ hψsmooth hψU hψbound Q,
    LpZeroExtensionLinear.norm_map]
  exact (NormalizedOneFormMetricOperator.weightedPull d).le_opNorm _

include hψ hψU in
theorem sq_norm_localizedOperator_le
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    ‖LocalizedNormalizedForcingBound.localizedOperator d hψsmooth hψbound
      (NormalizedOneFormMetricOperator.weightedPull d Q)‖^2 ≤
    ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d‖^2 *
      ‖SmoothBallMultiplier.multiply b r φ φ.continuous Q‖^2 := by
  simpa only [mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_localizedOperator_le d φ hψ hψsmooth hψU hψbound Q) 2

end
end YangMillsUniqueness.Geometry.WeightedForcingScalarPullback
