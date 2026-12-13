import YangMillsUniqueness.Geometry.MatrixFiber
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

namespace YangMillsUniqueness.Spatial

noncomputable section
open MeasureTheory WithLp Matrix
set_option maxSynthPendingDepth 2
open scoped ENNReal
open Geometry

abbrev CoefficientFiber (rank : ℕ) := PiLp 2 (fun _ : Fin 4 => MatrixFiber rank)

namespace CoefficientFiber
variable {rank : ℕ}

def adjointLeft (a : CoefficientFiber rank) (v : MatrixFiber rank) : CoefficientFiber rank :=
  toLp 2 (fun i => MatrixFiber.transpose (a i) * v)

def adjointRight (a : CoefficientFiber rank) (v : MatrixFiber rank) : CoefficientFiber rank :=
  toLp 2 (fun i => v * MatrixFiber.transpose (a i))

@[simp] theorem adjointLeft_apply (a : CoefficientFiber rank) (v : MatrixFiber rank) (i : Fin 4) :
    adjointLeft a v i = MatrixFiber.transpose (a i) * v := rfl
@[simp] theorem adjointRight_apply (a : CoefficientFiber rank) (v : MatrixFiber rank) (i : Fin 4) :
    adjointRight a v i = v * MatrixFiber.transpose (a i) := rfl

theorem norm_adjointLeft_le (a : CoefficientFiber rank) (v : MatrixFiber rank) :
    ‖adjointLeft a v‖ ≤ ‖a‖ * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := norm_mul_le (MatrixFiber.transpose (a i)) v
  rw [MatrixFiber.norm_transpose] at h
  simpa only [adjointLeft_apply, mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h

theorem norm_adjointRight_le (a : CoefficientFiber rank) (v : MatrixFiber rank) :
    ‖adjointRight a v‖ ≤ ‖a‖ * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := norm_mul_le v (MatrixFiber.transpose (a i))
  rw [MatrixFiber.norm_transpose, mul_comm] at h
  simpa only [adjointRight_apply, mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h

private theorem transpose_add (a b : MatrixFiber rank) :
    MatrixFiber.transpose (a + b) = MatrixFiber.transpose a + MatrixFiber.transpose b := by
  change ((MatrixFiber.toMatrix a + MatrixFiber.toMatrix b)ᵀ) = _
  exact Matrix.transpose_add _ _
private theorem transpose_smul (r : ℝ) (a : MatrixFiber rank) :
    MatrixFiber.transpose (r • a) = r • MatrixFiber.transpose a := by
  change ((r • MatrixFiber.toMatrix a)ᵀ) = _
  exact Matrix.transpose_smul _ _

private def adjointLeftLinear : CoefficientFiber rank →ₗ[ℝ] MatrixFiber rank →ₗ[ℝ] CoefficientFiber rank :=
  LinearMap.mk₂ ℝ adjointLeft
    (by intro a b v; ext i; simp [adjointLeft, add_mul])
    (by intro r a v; ext i; simp only [adjointLeft_apply, PiLp.smul_apply,
      transpose_smul, Reuse.real_smul_mul])
    (by intro a v w; ext i; simp [adjointLeft, mul_add])
    (by intro r a v; ext i; simp only [adjointLeft_apply, PiLp.smul_apply,
      Reuse.mul_real_smul])

private def adjointRightLinear : CoefficientFiber rank →ₗ[ℝ] MatrixFiber rank →ₗ[ℝ] CoefficientFiber rank :=
  LinearMap.mk₂ ℝ adjointRight
    (by intro a b v; ext i; simp [adjointRight, mul_add])
    (by intro r a v; ext i; simp only [adjointRight_apply, PiLp.smul_apply,
      transpose_smul, Reuse.mul_real_smul])
    (by intro a v w; ext i; simp [adjointRight, add_mul])
    (by intro r a v; ext i; simp only [adjointRight_apply, PiLp.smul_apply,
      Reuse.real_smul_mul])

def adjointLeftBilin : CoefficientFiber rank →L[ℝ] MatrixFiber rank →L[ℝ] CoefficientFiber rank :=
  adjointLeftLinear.mkContinuous₂ 1 (fun a v => by simpa [adjointLeftLinear] using norm_adjointLeft_le a v)
def adjointRightBilin : CoefficientFiber rank →L[ℝ] MatrixFiber rank →L[ℝ] CoefficientFiber rank :=
  adjointRightLinear.mkContinuous₂ 1 (fun a v => by simpa [adjointRightLinear] using norm_adjointRight_le a v)

@[simp] theorem adjointLeftBilin_apply (a : CoefficientFiber rank) (v : MatrixFiber rank) :
    adjointLeftBilin a v = adjointLeft a v := rfl
@[simp] theorem adjointRightBilin_apply (a : CoefficientFiber rank) (v : MatrixFiber rank) :
    adjointRightBilin a v = adjointRight a v := rfl

theorem norm_adjointLeftBilin_le : ‖adjointLeftBilin (rank := rank)‖ ≤ 1 :=
  adjointLeftLinear.mkContinuous₂_norm_le (by norm_num)
    (fun a v => by simpa [adjointLeftLinear] using norm_adjointLeft_le a v)
theorem norm_adjointRightBilin_le : ‖adjointRightBilin (rank := rank)‖ ≤ 1 :=
  adjointRightLinear.mkContinuous₂_norm_le (by norm_num)
    (fun a v => by simpa [adjointRightLinear] using norm_adjointRight_le a v)

end CoefficientFiber
end
end YangMillsUniqueness.Spatial
