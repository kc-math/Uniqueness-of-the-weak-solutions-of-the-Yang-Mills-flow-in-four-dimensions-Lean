import YangMillsUniqueness.Spatial.WeakMatrixProduct
import YangMillsUniqueness.Reuse.LpCommutator

/-!
# Critical L4-by-L4 matrix-coefficient products in L2

The actual differentiated matrix products have dimension-free Holder
bounds in the Frobenius and Euclidean coefficient norms. This supplies
L2 second-derivative terms when an actual gauge derivative is in L4.
-/

namespace YangMillsUniqueness.Spatial.CriticalMatrixProducts

noncomputable section
open MeasureTheory Geometry Filter
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {rank : ℕ}

theorem norm_rightCoefficients_le (Q : MatrixFiber rank) (D : CoefficientFiber rank) :
    ‖SmoothMatrixMultiplier.rightCoefficients Q D‖ ≤ ‖Q‖*‖D‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => MatrixFiber rank)
    (SmoothMatrixMultiplier.rightCoefficients Q D), mul_pow,
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => MatrixFiber rank) D, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := MatrixFiber.norm_mul_le (D i) Q
  rw [mul_comm] at h
  change ‖D i*Q‖^2 ≤ ‖Q‖^2*‖D i‖^2
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h

theorem norm_leftCoefficients_le (Q : MatrixFiber rank) (D : CoefficientFiber rank) :
    ‖WeakMatrixProduct.leftCoefficients Q D‖ ≤ ‖Q‖*‖D‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => MatrixFiber rank)
    (WeakMatrixProduct.leftCoefficients Q D), mul_pow,
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => MatrixFiber rank) D, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖Q*D i‖^2 ≤ ‖Q‖^2*‖D i‖^2
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (MatrixFiber.norm_mul_le Q (D i))

theorem norm_rightCoefficients_le_one : ‖SmoothMatrixMultiplier.rightCoefficients (rank := rank)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num)
  intro Q D
  simpa only [one_mul] using norm_rightCoefficients_le Q D

theorem norm_leftCoefficients_le_one : ‖WeakMatrixProduct.leftCoefficients (rank := rank)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num)
  intro Q D
  simpa only [one_mul] using norm_leftCoefficients_le Q D

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def right (Q : Lp (MatrixFiber rank) 4 μ) (D : Lp (CoefficientFiber rank) 4 μ) :
    Lp (CoefficientFiber rank) 2 μ :=
  SmoothMatrixMultiplier.rightCoefficients.holderL μ 4 4 2 Q D

def left (Q : Lp (MatrixFiber rank) 4 μ) (D : Lp (CoefficientFiber rank) 4 μ) :
    Lp (CoefficientFiber rank) 2 μ :=
  WeakMatrixProduct.leftCoefficients.holderL μ 4 4 2 Q D

theorem right_ae (Q : Lp (MatrixFiber rank) 4 μ) (D : Lp (CoefficientFiber rank) 4 μ) :
    ∀ᵐ x ∂μ, ∀ i, right μ Q D x i = D x i*Q x := by
  filter_upwards [(SmoothMatrixMultiplier.rightCoefficients (rank := rank)).coeFn_holder (r := 2) Q D]
    with x hx
  intro i
  change right μ Q D x = _ at hx
  rw [hx, SmoothMatrixMultiplier.rightCoefficients_apply]

theorem left_ae (Q : Lp (MatrixFiber rank) 4 μ) (D : Lp (CoefficientFiber rank) 4 μ) :
    ∀ᵐ x ∂μ, ∀ i, left μ Q D x i = Q x*D x i := by
  filter_upwards [(WeakMatrixProduct.leftCoefficients (rank := rank)).coeFn_holder (r := 2) Q D]
    with x hx
  intro i
  change left μ Q D x = _ at hx
  rw [hx, WeakMatrixProduct.leftCoefficients_apply]

theorem norm_right_le (Q : Lp (MatrixFiber rank) 4 μ) (D : Lp (CoefficientFiber rank) 4 μ) :
    ‖right μ Q D‖ ≤ ‖Q‖*‖D‖ := by
  have h := (SmoothMatrixMultiplier.rightCoefficients (rank := rank)).norm_holder_apply_apply_le (r := 2) Q D
  exact h.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right norm_rightCoefficients_le_one (norm_nonneg Q)) (norm_nonneg D))

theorem norm_left_le (Q : Lp (MatrixFiber rank) 4 μ) (D : Lp (CoefficientFiber rank) 4 μ) :
    ‖left μ Q D‖ ≤ ‖Q‖*‖D‖ := by
  have h := (WeakMatrixProduct.leftCoefficients (rank := rank)).norm_holder_apply_apply_le (r := 2) Q D
  exact h.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right norm_leftCoefficients_le_one (norm_nonneg Q)) (norm_nonneg D))

end
end YangMillsUniqueness.Spatial.CriticalMatrixProducts
