import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import YangMillsUniqueness.Reuse.RealCommutator

/-!
# Actual real matrix fibres with the Frobenius metric

The type wrapper fixes the Frobenius norm without installing conflicting
instances on Mathlib's ordinary matrix type. Its normed-ring multiplication
and real inner product use the same norm. All algebraic operations are the
usual matrix operations; the fibre is not an abstract supplied model.
-/

namespace YangMillsUniqueness.Geometry

noncomputable section

open scoped BigOperators Matrix
open WithLp

/-- Real square matrices carrying a fixed Frobenius metric. -/
def MatrixFiber (rank : ℕ) := Matrix (Fin rank) (Fin rank) ℝ

namespace MatrixFiber

variable {rank : ℕ}

instance : Ring (MatrixFiber rank) := inferInstanceAs (Ring (Matrix (Fin rank) (Fin rank) ℝ))
instance : NormedRing (MatrixFiber rank) :=
  Matrix.frobeniusNormedRing (m := Fin rank) (α := ℝ)
instance : Module ℝ (MatrixFiber rank) :=
  inferInstanceAs (Module ℝ (Matrix (Fin rank) (Fin rank) ℝ))
private def hilbertValue (A : MatrixFiber rank) :
    PiLp 2 (fun _ : Fin rank => PiLp 2 fun _ : Fin rank => ℝ) :=
  toLp 2 (fun i => toLp 2 (fun j => A i j))

instance : InnerProductSpace ℝ (MatrixFiber rank) where
  toNormedSpace := Matrix.frobeniusNormedSpace
  inner A B := inner ℝ (hilbertValue A) (hilbertValue B)
  norm_sq_eq_re_inner A := by
    change ‖hilbertValue A‖ ^ 2 = _
    exact norm_sq_eq_re_inner (hilbertValue A)
  conj_inner_symm A B := inner_conj_symm (hilbertValue A) (hilbertValue B)
  add_left A B C := by
    change inner ℝ (hilbertValue A + hilbertValue B) (hilbertValue C) = _
    exact inner_add_left _ _ _
  smul_left A B r := by
    change inner ℝ (r • hilbertValue A) (hilbertValue B) = _
    exact inner_smul_left _ _ _
instance : FiniteDimensional ℝ (MatrixFiber rank) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix (Fin rank) (Fin rank) ℝ))
instance : MeasurableSpace (MatrixFiber rank) := borel (MatrixFiber rank)
instance : BorelSpace (MatrixFiber rank) := ⟨rfl⟩

/-- The underlying ordinary matrix. -/
def toMatrix (A : MatrixFiber rank) : Matrix (Fin rank) (Fin rank) ℝ := A
/-- Regard an ordinary matrix as a Frobenius-metric fibre element. -/
def ofMatrix (A : Matrix (Fin rank) (Fin rank) ℝ) : MatrixFiber rank := A

@[simp] theorem toMatrix_ofMatrix (A : Matrix (Fin rank) (Fin rank) ℝ) :
    toMatrix (ofMatrix A) = A := rfl
@[simp] theorem ofMatrix_toMatrix (A : MatrixFiber rank) : ofMatrix (toMatrix A) = A := rfl
@[simp] theorem toMatrix_add (A B : MatrixFiber rank) : toMatrix (A + B) = toMatrix A + toMatrix B := rfl
@[simp] theorem toMatrix_sub (A B : MatrixFiber rank) : toMatrix (A - B) = toMatrix A - toMatrix B := rfl
@[simp] theorem toMatrix_mul (A B : MatrixFiber rank) : toMatrix (A * B) = toMatrix A * toMatrix B := rfl
@[simp] theorem toMatrix_smul (r : ℝ) (A : MatrixFiber rank) : toMatrix (r • A) = r • toMatrix A := rfl
@[simp] theorem toMatrix_zero : toMatrix (0 : MatrixFiber rank) = 0 := rfl
@[simp] theorem toMatrix_one : toMatrix (1 : MatrixFiber rank) = 1 := rfl

/-- The real Hilbert pairing is the entrywise Frobenius pairing. -/
theorem inner_eq_sum (A B : MatrixFiber rank) :
    inner ℝ A B = ∑ i, ∑ j, toMatrix A i j * toMatrix B i j := by
  change inner ℝ (toLp 2 (fun i => toLp 2 (fun j => toMatrix A i j)))
    (toLp 2 (fun i => toLp 2 (fun j => toMatrix B i j))) = _
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- No equivalence-of-norm assumption: the norm is exactly Frobenius. -/
theorem norm_sq_eq_sum (A : MatrixFiber rank) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (toMatrix A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp only [pow_two]

/-- The fixed metric and usual matrix multiplication satisfy the ring bound. -/
theorem norm_mul_le (A B : MatrixFiber rank) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  _root_.norm_mul_le A B

/-- The actual associative commutator has the standard matrix formula. -/
theorem commutator_eq (A B : MatrixFiber rank) :
    toMatrix ⁅A, B⁆ = toMatrix A * toMatrix B - toMatrix B * toMatrix A := rfl

/-- Ordinary transpose on the fixed Frobenius fibre. -/
def transpose (A : MatrixFiber rank) : MatrixFiber rank := ofMatrix (toMatrix A)ᵀ

@[simp] theorem toMatrix_transpose (A : MatrixFiber rank) :
    toMatrix (transpose A) = (toMatrix A)ᵀ := rfl
@[simp] theorem transpose_transpose (A : MatrixFiber rank) : transpose (transpose A) = A := rfl

theorem inner_eq_trace (A B : MatrixFiber rank) :
    inner ℝ A B = Matrix.trace ((toMatrix A)ᵀ * toMatrix B) := by
  rw [inner_eq_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Left matrix multiplication has transpose multiplication as Hilbert adjoint. -/
theorem inner_mul_left (q a v : MatrixFiber rank) :
    inner ℝ (q * a) v = inner ℝ a (transpose q * v) := by
  simp only [inner_eq_trace, toMatrix_mul, toMatrix_transpose, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Right matrix multiplication has right transpose multiplication as adjoint. -/
theorem inner_mul_right (a q v : MatrixFiber rank) :
    inner ℝ (a * q) v = inner ℝ a (v * transpose q) := by
  simp only [inner_eq_trace, toMatrix_mul, toMatrix_transpose, Matrix.transpose_mul]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

@[simp] theorem norm_transpose (A : MatrixFiber rank) : ‖transpose A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_sum, toMatrix_transpose, Matrix.transpose_apply]
  exact Finset.sum_comm

@[simp] theorem transpose_add (A B : MatrixFiber rank) :
    transpose (A + B) = transpose A + transpose B := rfl
@[simp] theorem transpose_neg (A : MatrixFiber rank) : transpose (-A) = -transpose A := rfl
@[simp] theorem transpose_one : transpose (1 : MatrixFiber rank) = 1 := by
  change (1 : Matrix (Fin rank) (Fin rank) ℝ)ᵀ = 1
  exact Matrix.transpose_one

theorem transpose_mul (A B : MatrixFiber rank) :
    transpose (A * B) = transpose B * transpose A := by
  change (toMatrix A * toMatrix B)ᵀ = (toMatrix B)ᵀ * (toMatrix A)ᵀ
  exact Matrix.transpose_mul _ _

/-- Transpose is an actual continuous real linear map for the fixed metric. -/
def transposeL : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  ({ toFun := transpose
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : MatrixFiber rank →ₗ[ℝ] MatrixFiber rank).mkContinuous 1 (by
       intro A
       change ‖transpose A‖ ≤ 1 * ‖A‖
       simp only [norm_transpose, one_mul, le_refl])

@[simp] theorem transposeL_apply (A : MatrixFiber rank) : transposeL A = transpose A := rfl

end MatrixFiber

end

end YangMillsUniqueness.Geometry
