import YangMillsUniqueness.Spatial.ThirdSobolevProductData

/-!
# Quantitative bounds for the actual W2,3 multiplication data

The sufficient constant uses the proved Linfinity value bound and the
proved L12 gradient bound, with the actual finite-volume L12-to-L6 map.
No multiplication estimate or space closure is assumed.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevProductData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance bounds_fact_two : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance bounds_fact_three : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance bounds_fact_six : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance bounds_fact_twelve : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance bounds_fact_infty : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance bounds_holder_six_six : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance finite_ball_bounds (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def sixBound (c : Domain) (r : ℝ) : ℝ :=
  ‖Lp.const 12 (domainMeasure (ball c r)) (1 : ℝ)‖ *
    (BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)

theorem sixBound_nonneg (hr : 0 < r) : 0 ≤ sixBound c r := by unfold sixBound; positivity

def bound (c : Domain) (r : ℝ) : ℝ :=
  41*ThirdSobolevBounded.bound c r + 32*(sixBound c r)^2

theorem bound_nonneg (hr : 0 < r) : 0 ≤ bound c r := by
  unfold bound
  exact add_nonneg (mul_nonneg (by norm_num) (ThirdSobolevBounded.bound_nonneg c hr)) (by positivity)

theorem norm_componentThree_le (i : Fin 4) (z : BallSpace rank c r) :
    ‖componentThree (rank := rank) (r := r) c i z‖ ≤ ‖z‖ :=
  (norm_component_le (ball c r) i _).trans (norm_gradient_le (ball c r) z)

theorem norm_hessianComponent_le (i j : Fin 4) (z : BallSpace rank c r) :
    ‖hessianComponent (rank := rank) (r := r) c i j z‖ ≤ ‖z‖ :=
  (norm_component_le (ball c r) j _).trans
    ((norm_row_le (ball c r) i _).trans (norm_hessian_le (ball c r) z))

theorem norm_componentSix_le (i : Fin 4) (z : BallSpace rank c r) :
    ‖componentSix (rank := rank) (r := r) c hr i z‖ ≤ sixBound c r*‖z‖ := by
  apply (norm_lowerSix_le (domainMeasure (ball c r)) (ThirdSobolevDrift.componentL c hr i z)).trans
  calc
    _ ≤ ‖Lp.const 12 (domainMeasure (ball c r)) (1 : ℝ)‖ *
        ((BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖z‖) :=
      mul_le_mul_of_nonneg_left (ThirdSobolevDrift.norm_componentTwelve_le c hr i z) (norm_nonneg _)
    _ = _ := by unfold sixBound; ring

private theorem norm_valueProduct_basic (z w : BallSpace rank c r) :
    ‖valueProduct (rank := rank) (r := r) c hr z w‖ ≤ ThirdSobolevBounded.bound c r*‖z‖*‖w‖ := by
  apply (norm_mulLp_le (domainMeasure (ball c r)) ∞ 3 3
    (ThirdSobolevBounded.valueInfinityL c hr z) (value (ball c r) w)).trans
  calc
    _ ≤ (ThirdSobolevBounded.bound c r*‖z‖)*‖w‖ :=
      mul_le_mul (ThirdSobolevBounded.norm_valueInfinity_le c hr z) (norm_value_le (ball c r) w)
        (norm_nonneg _) (mul_nonneg (ThirdSobolevBounded.bound_nonneg c hr) (norm_nonneg z))
    _ = _ := rfl

private theorem norm_product_right_value (T : BallSpace rank c r →L[ℝ] MatrixThree rank c r)
    (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (z w : BallSpace rank c r) :
    ‖mulLp (domainMeasure (ball c r)) 3 ∞ 3 (T z) (ThirdSobolevBounded.valueInfinityL c hr w)‖ ≤
      ThirdSobolevBounded.bound c r*‖z‖*‖w‖ := by
  apply (norm_mulLp_le _ 3 ∞ 3 _ _).trans
  calc
    _ ≤ ‖z‖*(ThirdSobolevBounded.bound c r*‖w‖) :=
      mul_le_mul (hT z) (ThirdSobolevBounded.norm_valueInfinity_le c hr w) (norm_nonneg _) (norm_nonneg z)
    _ = _ := by ring

private theorem norm_product_left_value (T : BallSpace rank c r →L[ℝ] MatrixThree rank c r)
    (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (z w : BallSpace rank c r) :
    ‖mulLp (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr z) (T w)‖ ≤
      ThirdSobolevBounded.bound c r*‖z‖*‖w‖ := by
  apply (norm_mulLp_le _ ∞ 3 3 _ _).trans
  exact mul_le_mul (ThirdSobolevBounded.norm_valueInfinity_le c hr z) (hT w) (norm_nonneg _) (mul_nonneg (ThirdSobolevBounded.bound_nonneg c hr) (norm_nonneg z))

private theorem norm_product_six (i j : Fin 4) (z w : BallSpace rank c r) :
    ‖mulLp (domainMeasure (ball c r)) 6 6 3 (componentSix (rank := rank) (r := r) c hr i z) (componentSix (rank := rank) (r := r) c hr j w)‖ ≤
      (sixBound c r)^2*‖z‖*‖w‖ := by
  apply (norm_mulLp_le _ 6 6 3 _ _).trans
  calc
    _ ≤ (sixBound c r*‖z‖)*(sixBound c r*‖w‖) :=
      mul_le_mul (norm_componentSix_le c hr i z) (norm_componentSix_le c hr j w)
        (norm_nonneg _) (mul_nonneg (sixBound_nonneg c hr) (norm_nonneg z))
    _ = _ := by ring

private theorem norm_gradientComponent_basic (i : Fin 4) (z w : BallSpace rank c r) :
    ‖gradientComponent (rank := rank) (r := r) c hr i z w‖ ≤ 2*ThirdSobolevBounded.bound c r*‖z‖*‖w‖ := by
  change ‖mulLp _ 3 ∞ 3 _ _ + mulLp _ ∞ 3 3 _ _‖ ≤ _
  apply (norm_add_le _ _).trans
  have hl := norm_product_right_value c hr (componentThree (rank := rank) (r := r) c i) (norm_componentThree_le c i) z w
  have hr' := norm_product_left_value c hr (componentThree (rank := rank) (r := r) c i) (norm_componentThree_le c i) z w
  calc
    _ ≤ ThirdSobolevBounded.bound c r*‖z‖*‖w‖ + ThirdSobolevBounded.bound c r*‖z‖*‖w‖ :=
      add_le_add hl hr'
    _ = _ := by ring

private theorem norm_hessianEntry_basic (i j : Fin 4) (z w : BallSpace rank c r) :
    ‖hessianEntry (rank := rank) (r := r) c hr i j z w‖ ≤
      (2*ThirdSobolevBounded.bound c r+2*(sixBound c r)^2)*‖z‖*‖w‖ := by
  let A := mulLp (domainMeasure (ball c r)) 3 ∞ 3 (hessianComponent (rank := rank) (r := r) c i j z) (ThirdSobolevBounded.valueInfinityL c hr w)
  let B := mulLp (domainMeasure (ball c r)) 6 6 3 (componentSix (rank := rank) (r := r) c hr i z) (componentSix (rank := rank) (r := r) c hr j w)
  let C := mulLp (domainMeasure (ball c r)) 6 6 3 (componentSix (rank := rank) (r := r) c hr j z) (componentSix (rank := rank) (r := r) c hr i w)
  let D := mulLp (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr z) (hessianComponent (rank := rank) (r := r) c i j w)
  change ‖A+B+C+D‖ ≤ _
  have htri : ‖A+B+C+D‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ :=
    (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) _)
  have hA := norm_product_right_value c hr (hessianComponent (rank := rank) (r := r) c i j)
    (norm_hessianComponent_le c i j) z w
  have hB := norm_product_six c hr i j z w
  have hC := norm_product_six c hr j i z w
  have hD := norm_product_left_value c hr (hessianComponent (rank := rank) (r := r) c i j)
    (norm_hessianComponent_le c i j) z w
  calc
    _ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := htri
    _ ≤ ThirdSobolevBounded.bound c r*‖z‖*‖w‖ + (sixBound c r)^2*‖z‖*‖w‖ +
        (sixBound c r)^2*‖z‖*‖w‖ + ThirdSobolevBounded.bound c r*‖z‖*‖w‖ :=
      add_le_add (add_le_add (add_le_add hA hB) hC) hD
    _ = _ := by ring

private theorem norm_gradientProduct_basic (z w : BallSpace rank c r) :
    ‖gradientProduct (rank := rank) (r := r) c hr z w‖ ≤ 8*ThirdSobolevBounded.bound c r*‖z‖*‖w‖ := by
  rw [gradientProduct_assemble]
  apply (HilbertArrayLp.norm_assemble_le_sum _ _ _).trans
  calc
    _ ≤ ∑ _i : Fin 4, 2*ThirdSobolevBounded.bound c r*‖z‖*‖w‖ :=
      Finset.sum_le_sum fun i _ => norm_gradientComponent_basic c hr i z w
    _ = _ := by simp; ring

private theorem norm_hessianRowProduct_basic (i : Fin 4) (z w : BallSpace rank c r) :
    ‖hessianRowProduct (rank := rank) (r := r) c hr i z w‖ ≤
      4*(2*ThirdSobolevBounded.bound c r+2*(sixBound c r)^2)*‖z‖*‖w‖ := by
  rw [hessianRowProduct_assemble]
  apply (HilbertArrayLp.norm_assemble_le_sum _ _ _).trans
  calc
    _ ≤ ∑ _j : Fin 4, (2*ThirdSobolevBounded.bound c r+2*(sixBound c r)^2)*‖z‖*‖w‖ :=
      Finset.sum_le_sum fun j _ => norm_hessianEntry_basic c hr i j z w
    _ = _ := by simp; ring

private theorem norm_hessianProduct_basic (z w : BallSpace rank c r) :
    ‖hessianProduct (rank := rank) (r := r) c hr z w‖ ≤
      (32*ThirdSobolevBounded.bound c r+32*(sixBound c r)^2)*‖z‖*‖w‖ := by
  rw [hessianProduct_assemble]
  apply (HilbertArrayLp.norm_assemble_le_sum _ _ _).trans
  calc
    _ ≤ ∑ _i : Fin 4, 4*(2*ThirdSobolevBounded.bound c r+2*(sixBound c r)^2)*‖z‖*‖w‖ :=
      Finset.sum_le_sum fun i _ => norm_hessianRowProduct_basic c hr i z w
    _ = _ := by simp; ring

theorem norm_valueProduct_le (z w : BallSpace rank c r) :
    ‖valueProduct (rank := rank) (r := r) c hr z w‖ ≤ bound c r*‖z‖*‖w‖ := by
  apply (norm_valueProduct_basic c hr z w).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
  unfold bound
  have h := ThirdSobolevBounded.bound_nonneg c hr
  nlinarith [sq_nonneg (sixBound c r)]

theorem norm_gradientProduct_le (z w : BallSpace rank c r) :
    ‖gradientProduct (rank := rank) (r := r) c hr z w‖ ≤ bound c r*‖z‖*‖w‖ := by
  apply (norm_gradientProduct_basic c hr z w).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
  unfold bound
  have h := ThirdSobolevBounded.bound_nonneg c hr
  nlinarith [sq_nonneg (sixBound c r)]

theorem norm_hessianProduct_le (z w : BallSpace rank c r) :
    ‖hessianProduct (rank := rank) (r := r) c hr z w‖ ≤ bound c r*‖z‖*‖w‖ := by
  apply (norm_hessianProduct_basic c hr z w).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
  unfold bound
  have h := ThirdSobolevBounded.bound_nonneg c hr
  nlinarith

end
end YangMillsUniqueness.Spatial.ThirdSobolevProductData
