import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Skew-symmetric cancellation

The Frobenius products in (4.47) vanish for every matrix `H`. No special
orthogonality property of the difference of gauges is needed for cancellation.
-/

open Matrix

set_option linter.unusedSimpArgs false

namespace YangMillsUniqueness.Gauge

variable {n : Type*} [Fintype n]

def frobeniusPair (A B : Matrix n n ℝ) : ℝ := Matrix.trace (Aᵀ * B)

theorem trace_symmetric_mul_skew (P s : Matrix n n ℝ)
    (hP : Pᵀ = P) (hs : sᵀ = -s) : Matrix.trace (P * s) = 0 := by
  have h : Matrix.trace (P * s) = -Matrix.trace (P * s) := by
    calc
      Matrix.trace (P * s) = Matrix.trace (P * s)ᵀ := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (sᵀ * Pᵀ) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace ((-s) * P) := by rw [hs, hP]
      _ = -Matrix.trace (s * P) := by rw [neg_mul, Matrix.trace_neg]
      _ = -Matrix.trace (P * s) := by rw [Matrix.trace_mul_comm]
  linarith

/-- The right-action cancellation in (4.47). -/
theorem frobenius_right_skew_zero (H s : Matrix n n ℝ) (hs : sᵀ = -s) :
    frobeniusPair H (H * s) = 0 := by
  unfold frobeniusPair
  rw [← Matrix.mul_assoc]
  apply trace_symmetric_mul_skew _ s _ hs
  simp [Matrix.transpose_mul]

/-- The left-action cancellation in (4.47). -/
theorem frobenius_left_skew_zero (H s : Matrix n n ℝ) (hs : sᵀ = -s) :
    frobeniusPair H (s * H) = 0 := by
  unfold frobeniusPair
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  apply trace_symmetric_mul_skew _ s _ hs
  simp [Matrix.transpose_mul]

/-- The skew terms in the full overlap difference equation do not change energy. -/
theorem frobenius_skew_difference_zero (H si sj : Matrix n n ℝ)
    (hi : siᵀ = -si) (hj : sjᵀ = -sj) :
    frobeniusPair H (H * sj - si * H) = 0 := by
  simp only [frobeniusPair, mul_sub, Matrix.trace_sub]
  change frobeniusPair H (H * sj) - frobeniusPair H (si * H) = 0
  rw [frobenius_right_skew_zero H sj hj, frobenius_left_skew_zero H si hi, sub_self]

end YangMillsUniqueness.Gauge
