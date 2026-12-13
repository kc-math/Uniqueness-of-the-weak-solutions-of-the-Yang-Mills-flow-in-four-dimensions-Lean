import YangMillsUniqueness.Analysis.DiscreteRelativeGenerator
import YangMillsUniqueness.Spatial.WeakBallPoincare

/-!
# Physical stability of normalized actual Coulomb nodes

Identity optimality among constant rotations bounds a relative gauge's
distance to identity by twice its variance. The proved ball Poincare
inequality and relative-gauge equation turn this into an L2 increment
bound by the physical connection difference. No node stability estimate
is assumed.
-/

namespace YangMillsUniqueness.Spatial.NormalizedGaugeStability

noncomputable section
open MeasureTheory Geometry Filter Set Metric
open WeakCoulombAlignment DiscreteRelativeGenerator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}
local instance : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem node_norm_sub_le (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (R S : Node G c r)
    (hsmall : (17*(SmoothBallSobolev.smoothConstant : ℝ))*
      (‖R.connection.four‖+‖S.connection.four‖) ≤ 1/2)
    (hmin : ∀ b ∈ G.carrier,
      (∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*S.gauge.val x-1‖^2
        ∂domainMeasure (ball c r)) ≤
        ∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*S.gauge.val x-b‖^2
          ∂domainMeasure (ball c r)) :
    ‖S.gauge.val-R.gauge.val‖ ≤ (32*r)*‖S.physical-R.physical‖ := by
  let q := RelativeGaugeSobolev.relative G R.gauge S.gauge
  let D := RelativeGaugeSobolev.gradient G R.gauge S.gauge R.derivative S.derivative
  let z := RelativeGaugeSobolev.increment G R.gauge S.gauge
  have hμ : domainMeasure (ball c r) ≠ 0 := by
    change volume.restrict (ball c r) ≠ 0
    exact mt Measure.restrict_eq_zero.mp (measure_ball_pos volume c hr).ne'
  have hq : WeakGradient (ball c r) q D :=
    RelativeGaugeSobolev.weakGradient G R.gauge S.gauge hr R.derivative S.derivative
      R.weak_gradient S.weak_gradient
  have hD := RelativeGaugeStability.norm_gradient_le_physical_difference hr G
    R.gauge S.gauge R.derivative S.derivative R.physical S.physical
    R.connection S.connection R.weak_gradient S.weak_gradient R.derivative_ae S.derivative_ae
    R.lie S.lie hsmall
  change ‖D‖ ≤ 2*‖R.physical-S.physical‖ at hD
  rw [norm_sub_rev R.physical] at hD
  have hminq (b : MatrixFiber rank) (hb : b ∈ G.carrier) :
      (∫ x, ‖q x-1‖^2 ∂domainMeasure (ball c r)) ≤
        ∫ x, ‖q x-b‖^2 ∂domainMeasure (ball c r) := by
    have he (v : MatrixFiber rank) :
        (∫ x, ‖q x-v‖^2 ∂domainMeasure (ball c r)) =
          ∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*S.gauge.val x-v‖^2
            ∂domainMeasure (ball c r) := by
      apply integral_congr_ae
      filter_upwards [RelativeGaugeSobolev.relative_ae G R.gauge S.gauge] with x hx
      rw [hx]
    rw [he 1, he b]
    exact hmin b hb
  obtain ⟨b, hb, _hbest, hvar⟩ := CoulombStability.exists_minimizing_constant_finite_measure
    (domainMeasure (ball c r)) hμ q (Lp.memLp q) G.isCompact_carrier
    (RelativeGaugeSobolev.relative_mem G R.gauge S.gauge)
  have hp := WeakBallPoincare.weak_ball_poincare c hr (Lp.memLp q) (Lp.memLp D) hq
  have hn : ‖D‖^2 = ∫ x, ‖D x‖^2 ∂domainMeasure (ball c r) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hz : ‖z‖^2 = ∫ x, ‖q x-1‖^2 ∂domainMeasure (ball c r) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [RelativeGaugeSobolev.increment_ae G R.gauge S.gauge] with x hx
    change inner ℝ (z x) (z x) = _
    rw [hx, real_inner_self_eq_norm_sq]
  have hsq : ‖z‖^2 ≤ 128*r^2*‖D‖^2 := by
    rw [hz, hn]
    change (∫ x, ‖q x-1‖^2 ∂domainMeasure (ball c r)) ≤
      128*r^2*(∫ x in ball c r, ‖D x‖^2)
    have h := (hminq b hb).trans hvar
    change (∫ x, ‖q x-1‖^2 ∂domainMeasure (ball c r)) ≤
      2*(∫ x in ball c r, ‖q x-BallPoincare.mean (domainMeasure (ball c r)) q‖^2) at h
    nlinarith
  have hzbound : ‖z‖ ≤ 16*r*‖D‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [sq_nonneg (r*‖D‖)]
  have hznorm : ‖z‖ = ‖S.gauge.val-R.gauge.val‖ :=
    RelativeGaugeSobolev.norm_increment G R.gauge S.gauge
  rw [hznorm] at hzbound
  calc
    ‖S.gauge.val-R.gauge.val‖ ≤ 16*r*‖D‖ := hzbound
    _ ≤ 16*r*(2*‖S.physical-R.physical‖) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (32*r)*‖S.physical-R.physical‖ := by ring

/-- The existing uniform small-Coulomb branch margin implies normalized
physical node stability with the explicit constant `32*r`. -/
theorem node_norm_sub_le_of_bound (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (R S : Node G c r) {ρ : ℝ}
    (hρ : 8*CoulombBallSobolev.criticalConstant*ρ ≤ 1)
    (hR : ‖R.connection.four‖ ≤ ρ) (hS : ‖S.connection.four‖ ≤ ρ)
    (hmin : ∀ b ∈ G.carrier,
      (∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*S.gauge.val x-1‖^2
        ∂domainMeasure (ball c r)) ≤
        ∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*S.gauge.val x-b‖^2
          ∂domainMeasure (ball c r)) :
    ‖S.gauge.val-R.gauge.val‖ ≤ (32*r)*‖S.physical-R.physical‖ := by
  apply node_norm_sub_le hr G R S _ hmin
  have hC : 0 ≤ (SmoothBallSobolev.smoothConstant : ℝ) := by positivity
  dsimp only [CoulombBallSobolev.criticalConstant] at hρ
  nlinarith

end
end YangMillsUniqueness.Spatial.NormalizedGaugeStability
