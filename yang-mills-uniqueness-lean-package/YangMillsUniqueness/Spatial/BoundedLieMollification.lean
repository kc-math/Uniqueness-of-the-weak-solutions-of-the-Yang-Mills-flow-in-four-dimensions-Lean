import YangMillsUniqueness.Spatial.LpMollification
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-! The actual normalized smooth convolutions preserve the original
essential bound and closed Lie subspace. These properties are proved for
the same mollifiers already used for strong weak-Sobolev approximation. -/

namespace YangMillsUniqueness.Spatial.BoundedLieMollification
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
variable {rank : ℕ} (φ : ContDiffBump (0 : Domain))
  (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
  {C : ℝ} (hq : ∀ᵐ x ∂volume, ‖q x‖≤C)

include hq

theorem integrable_kernel (x : Domain) :
    Integrable (fun y => φ.normed volume (x-y) • q y) volume := by
  have hi : Integrable (fun y => φ.normed volume (x-y)*C) volume :=
    ((φ.integrable_normed (μ := volume)).comp_sub_left x).mul_const C
  apply hi.mono'
    (((φ.continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable q))
  filter_upwards [hq] with y hy
  change ‖φ.normed volume (x-y) • q y‖≤φ.normed volume (x-y)*C
  rw [norm_smul,Real.norm_of_nonneg (φ.nonneg_normed (x-y))]
  exact mul_le_mul_of_nonneg_left hy (φ.nonneg_normed _)

theorem norm_smooth_le (x : Domain) :
    ‖WeakDerivativeConvolution.smooth (φ.normed volume) q x‖≤C := by
  rw [WeakDerivativeConvolution.smooth_apply]
  calc
    _ ≤ ∫ y, ‖φ.normed volume (x-y) • q y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, φ.normed volume (x-y)*C := by
      apply integral_mono_ae (integrable_kernel φ q hq x).norm
        (((φ.integrable_normed (μ := volume)).comp_sub_left x).mul_const C)
      filter_upwards [hq] with y hy
      rw [norm_smul,Real.norm_of_nonneg (φ.nonneg_normed (x-y))]
      exact mul_le_mul_of_nonneg_left hy (φ.nonneg_normed _)
    _ = C := by
      rw [integral_mul_const,integral_sub_left_eq_self _ volume x,φ.integral_normed,one_mul]

theorem smooth_lie (G : ClosedMatrixGroup rank) (hLie : ∀ᵐ x ∂volume, q x∈G.lie) (x : Domain) :
    WeakDerivativeConvolution.smooth (φ.normed volume) q x∈G.lie := by
  apply G.lie.starProjection_eq_self_iff.mp
  rw [WeakDerivativeConvolution.smooth_apply,
    ← G.lie.starProjection.integral_comp_comm (integrable_kernel φ q hq x)]
  apply integral_congr_ae
  filter_upwards [hLie] with y hy
  rw [map_smul,G.lie.starProjection_eq_self_iff.mpr hy]

end
end YangMillsUniqueness.Spatial.BoundedLieMollification
