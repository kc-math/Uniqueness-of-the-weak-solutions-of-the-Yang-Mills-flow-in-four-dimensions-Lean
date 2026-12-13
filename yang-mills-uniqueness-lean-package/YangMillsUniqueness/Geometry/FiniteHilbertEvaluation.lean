import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Dimension-independent estimates for evaluation of an actual
Hilbert--Schmidt coefficient array. Both one- and two-tensor estimates
follow from finite Cauchy--Schwarz and orthonormal expansion. -/

namespace YangMillsUniqueness.Geometry.FiniteHilbertEvaluation
noncomputable section
open scoped BigOperators
variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_sum_smul_sq_le (a : ι → ℝ) (v : ι → V) :
    ‖∑ i, a i • v i‖ ^ 2 ≤ (∑ i, (a i) ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
  have hn : ‖∑ i, a i • v i‖ ≤ ∑ i, |a i| * ‖v i‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => a i • v i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖v i‖)
  exact ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans h).trans_eq (by simp only [sq_abs])

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem evaluation_sq_le (u : OrthonormalBasis ι ℝ H) (L : H →L[ℝ] V) (v : H) :
    ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 * (∑ a, ‖L (u a)‖ ^ 2) := by
  have h := norm_sum_smul_sq_le (fun a => u.repr v a) (fun a => L (u a))
  have he : ∑ a, (u.repr v a) ^ 2 = ‖v‖ ^ 2 := by
    calc
      _ = ‖u.repr v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      _ = _ := congrArg (fun t : ℝ => t ^ 2) (u.repr.norm_map v)
  simp_rw [← map_smul] at h
  rw [← map_sum, u.sum_repr, he] at h
  exact h

theorem tensor_evaluation_sq_le (u : OrthonormalBasis ι ℝ H) (L : H →L[ℝ] H →L[ℝ] V) (v w : H) :
    ‖L v w‖ ^ 2 ≤ (‖v‖ ^ 2 * ‖w‖ ^ 2) * (∑ a, ∑ b, ‖L (u a) (u b)‖ ^ 2) := by
  have h1 := evaluation_sq_le u (L v) w
  have h2 : ∑ b, ‖L v (u b)‖ ^ 2 ≤ ‖v‖ ^ 2 * (∑ a, ∑ b, ‖L (u a) (u b)‖ ^ 2) := by
    calc
      _ ≤ ∑ b, ‖v‖ ^ 2 * (∑ a, ‖(L.flip (u b)) (u a)‖ ^ 2) :=
        Finset.sum_le_sum (fun b _ => evaluation_sq_le u (L.flip (u b)) v)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; rfl
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))).trans_eq (by ring)

end
end YangMillsUniqueness.Geometry.FiniteHilbertEvaluation
