import YangMillsUniqueness.Analysis.ClosedGroupLogarithmLp
import YangMillsUniqueness.Geometry.MinimizingRotationVariation

/-!
# Constant matrix rotations on actual spatial L2 fields

Right multiplication is a constructed bounded linear operator. A skew
matrix gives zero self-pairing, and actual minimizing constants give the
node stationarity equation through the proved group exponential curves.
-/

namespace YangMillsUniqueness.Geometry.MatrixRotationLp

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def right (ξ : MatrixFiber rank) : Lp (MatrixFiber rank) 2 μ →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
  ((Reuse.realMultiplication (V := MatrixFiber rank)).flip ξ).compLpL 2 μ

theorem right_ae (ξ : MatrixFiber rank) (Q : Lp (MatrixFiber rank) 2 μ) :
    right ξ Q =ᵐ[μ] fun x => Q x*ξ := by
  simpa only [right, ContinuousLinearMap.flip_apply, Reuse.realMultiplication_apply] using
    ((Reuse.realMultiplication (V := MatrixFiber rank)).flip ξ).coeFn_compLpL (p := 2) (μ := μ) Q

theorem inner_self_right_skew (ξ : MatrixFiber rank)
    (hξ : MatrixFiber.transpose ξ = -ξ) (Q : Lp (MatrixFiber rank) 2 μ) :
    inner ℝ Q (right ξ Q) = 0 := by
  rw [L2.inner_def]
  have hzero : MatrixFiber.transpose (0 : MatrixFiber rank) = -(0 : MatrixFiber rank) := by
    change MatrixFiber.transposeL (0 : MatrixFiber rank) = -(0 : MatrixFiber rank)
    rw [map_zero, neg_zero]
  calc
    (∫ x, inner ℝ (Q x) (right ξ Q x) ∂μ) = ∫ _x : Ω, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [right_ae ξ Q] with x hx
      rw [hx]
      simpa only [zero_mul, sub_zero] using Gauge.inner_two_sided_skew_zero (Q x) 0 ξ hzero hξ
    _ = 0 := integral_zero _ _

theorem stationary_increment_of_minimum [IsFiniteMeasure μ]
    (G : ClosedMatrixGroup rank)
    (Q : ClosedGroupLogarithmLp.Value (μ := μ) G) (R : Lp (MatrixFiber rank) 2 μ)
    (hmin : ∀ b ∈ G.carrier,
      (∫ x, ‖MatrixFiber.transpose (Q.val x)*R x-1‖^2 ∂μ) ≤
        ∫ x, ‖MatrixFiber.transpose (Q.val x)*R x-b‖^2 ∂μ)
    (ξ : MatrixFiber rank) (hξ : ξ ∈ G.lie) :
    inner ℝ (R-Q.val) (right ξ Q.val) = 0 := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • ξ)) ξ 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const ξ (0 : ℝ)
  have hz := MinimizingRotationVariation.integral_inner_sub_eq_zero_of_minimizing_curve
    μ (ClosedGroupLogarithmLp.memLp G Q R) hmin
    (fun t : ℝ => NormedSpace.exp (t • ξ)) (by simp only [zero_smul, NormedSpace.exp_zero])
    (Eventually.of_forall (fun t => (G.mem_lie ξ).mp hξ t)) hd
  rw [L2.inner_def]
  calc
    (∫ x, inner ℝ ((R-Q.val) x) (right ξ Q.val x) ∂μ) =
        ∫ x, inner ℝ (MatrixFiber.transpose (Q.val x)*R x-1) ξ ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub R Q.val, right_ae ξ Q.val, Q.property] with x hs hr hQ
      rw [hs, hr]
      change inner ℝ (R x-Q.val x) (Q.val x*ξ) = _
      calc
        inner ℝ (R x-Q.val x) (Q.val x*ξ) = inner ℝ (Q.val x*ξ) (R x-Q.val x) := real_inner_comm _ _
        _ = inner ℝ ξ (MatrixFiber.transpose (Q.val x)*(R x-Q.val x)) := MatrixFiber.inner_mul_left _ _ _
        _ = inner ℝ (MatrixFiber.transpose (Q.val x)*R x-1) ξ := by
          rw [mul_sub, G.left_inverse hQ]
          exact real_inner_comm _ _
    _ = 0 := hz

end
end YangMillsUniqueness.Geometry.MatrixRotationLp
