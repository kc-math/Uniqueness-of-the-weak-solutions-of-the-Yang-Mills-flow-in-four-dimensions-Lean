import YangMillsUniqueness.Geometry.OrthogonalTarget
import YangMillsUniqueness.Geometry.MatrixAlgebra
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Actual closed orthogonal matrix groups

The input is a closed subset of the real Frobenius matrices containing
identity and closed under multiplication and transpose. Compactness is
proved from orthogonality. The full orthogonal group is a constructed
example, and proper or disconnected subgroups are allowed.

The compact-group organization and orthogonal power-difference argument
are adapted from YM/Gauge/MatrixGroup.lean and YM/Gauge/Lie.lean in
https://github.com/yang-mills-group/OpenAI-YM-20261028 at revision
3456e5e75cf8d4cd558955a5c7638fba2d68f464 (Apache-2.0).
The port uses the existing real MatrixFiber and Lean 4.24.0 interfaces.
See OPENAI_YM_REUSE.md and third_party_licenses/OpenAI-YM-Apache-2.0.txt.
-/

namespace YangMillsUniqueness.Geometry

structure ClosedMatrixGroup (rank : ℕ) where
  carrier : Set (MatrixFiber rank)
  closed : IsClosed carrier
  one_mem : (1 : MatrixFiber rank) ∈ carrier
  mul_mem : ∀ {Q R}, Q ∈ carrier → R ∈ carrier → Q*R ∈ carrier
  transpose_mem : ∀ {Q}, Q ∈ carrier → MatrixFiber.transpose Q ∈ carrier
  orthogonal : ∀ Q ∈ carrier, Q*MatrixFiber.transpose Q = 1

namespace ClosedMatrixGroup

noncomputable section
open Set Metric
open scoped Matrix
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ}

variable (G : ClosedMatrixGroup rank)

theorem isCompact_carrier : IsCompact G.carrier :=
  OrthogonalTarget.isCompact_carrier.of_isClosed_subset G.closed (fun Q hQ => G.orthogonal Q hQ)

theorem left_inverse {Q : MatrixFiber rank} (hQ : Q ∈ G.carrier) : MatrixFiber.transpose Q*Q = 1 := by
  simpa only [MatrixFiber.transpose_transpose] using G.orthogonal _ (G.transpose_mem hQ)

theorem pow_mem {Q : MatrixFiber rank} (hQ : Q ∈ G.carrier) (k : ℕ) : Q^k ∈ G.carrier := by
  induction k with
  | zero => simpa only [pow_zero] using G.one_mem
  | succ k ih => simpa only [pow_succ] using G.mul_mem ih hQ

def fullOrthogonal (rank : ℕ) : ClosedMatrixGroup rank where
  carrier := OrthogonalTarget.carrier rank
  closed := OrthogonalTarget.isClosed_carrier
  one_mem := OrthogonalTarget.one_mem
  mul_mem := OrthogonalTarget.mul_mem
  transpose_mem := fun {Q} hQ => by
    change MatrixFiber.transpose Q*MatrixFiber.transpose (MatrixFiber.transpose Q) = 1
    rw [MatrixFiber.transpose_transpose]
    change (MatrixFiber.toMatrix Q)ᵀ*MatrixFiber.toMatrix Q = 1
    exact mul_eq_one_comm.mp hQ
  orthogonal := fun _ hQ => hQ

/-- Orthogonal factors give a telescoping bound without an exponential
constant. This is the power estimate used in the imported tangent argument. -/
theorem orthogonal_pow_difference (A B : MatrixFiber rank)
    (ha : A ∈ OrthogonalTarget.carrier rank) (hb : B ∈ OrthogonalTarget.carrier rank) (k : ℕ) :
    ‖A^k-B^k‖ ≤ (k : ℝ)*‖A-B‖ := by
  induction k with
  | zero => simp only [pow_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    calc
      _ = ‖A^k*(A-B)+(A^k-B^k)*B‖ := by
        simp only [pow_succ, mul_sub, sub_mul]
        congr 1
        abel
      _ ≤ ‖A^k*(A-B)‖+‖(A^k-B^k)*B‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [Gauge.norm_left_mul_orthogonal _ _ ((fullOrthogonal rank).left_inverse ((fullOrthogonal rank).pow_mem ha k)),
          Gauge.norm_right_mul_orthogonal _ B hb, Nat.cast_add_one, add_mul, one_mul]
        linarith

end
end ClosedMatrixGroup
end YangMillsUniqueness.Geometry
