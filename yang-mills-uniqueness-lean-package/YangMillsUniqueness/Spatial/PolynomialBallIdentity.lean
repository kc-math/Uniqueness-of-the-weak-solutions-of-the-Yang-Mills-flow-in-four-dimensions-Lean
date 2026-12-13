import YangMillsUniqueness.Spatial.PolynomialNeumannCalculus
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite

/-!
# Polynomial identity from an actual open four-ball

An explicit infinite-sided coordinate box lies strictly inside every
positive-radius ball. Equality of actual polynomial functions on that
ball therefore implies equality of their multivariate polynomials.
-/

namespace YangMillsUniqueness.Spatial.PolynomialBallIdentity
noncomputable section
open MvPolynomial Geometry Set Metric
open PolynomialNeumannAlgebra PolynomialNeumannCalculus WeakCoulombAlignment
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem eq_of_realize_eq_on_ball {r : ℝ} (hr : 0 < r) {p q : Poly (Fin 4)}
    (he : ∀ x ∈ ball (0 : Domain) r, realize p x = realize q x) : p = q := by
  apply MvPolynomial.funext_set (fun _ : Fin 4 => Ioo (-r/4) (r/4))
    (fun _ => Set.Ioo_infinite (by linarith))
  intro x hx
  let y : Domain := WithLp.toLp 2 x
  have hxi (i : Fin 4) : |x i| ≤ r/4 := by
    have hi := hx i (mem_univ i)
    exact (abs_le.mpr ⟨by linarith [hi.1], le_of_lt hi.2⟩)
  have hs : ∑ i : Fin 4, ‖y i‖^2 ≤ ∑ _i : Fin 4, (r/4)^2 := by
    apply Finset.sum_le_sum
    intro i _
    change ‖x i‖^2 ≤ (r/4)^2
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hxi i)
  have hn : ‖y‖^2 ≤ r^2/4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact hs.trans_eq (by simp; ring)
  have hy : y ∈ ball (0 : Domain) r := by
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg y]
  exact he y hy

theorem eq_zero_of_realize_zero_on_ball {r : ℝ} (hr : 0 < r) {p : Poly (Fin 4)}
    (he : ∀ x ∈ ball (0 : Domain) r, realize p x = 0) : p = 0 :=
  eq_of_realize_eq_on_ball hr (by simpa only [realize, evaluate, map_zero] using he)

end
end YangMillsUniqueness.Spatial.PolynomialBallIdentity
