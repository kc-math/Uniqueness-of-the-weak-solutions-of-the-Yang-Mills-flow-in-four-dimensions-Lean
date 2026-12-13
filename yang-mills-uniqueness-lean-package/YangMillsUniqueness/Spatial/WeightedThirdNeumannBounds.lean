import YangMillsUniqueness.Spatial.WeightedThirdNeumannInverse

/-! Explicit bounds from actual smooth coefficient multipliers and their
first derivatives. These control the constructed boundary inverse's
defect; neither an elliptic norm bound nor regularity is assumed. -/

namespace YangMillsUniqueness.Spatial.WeightedThirdNeumannBounds
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator WeightedThirdNeumannSource
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}
  (B : Fin 4 → Fin 4 → Domain → ℝ)
  (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))

def coefficientSize : ℝ := ∑ i : Fin 4, ∑ j : Fin 4,
  (‖multiply (rank := rank) (r := r) (B i j) (hB i j).continuous‖ +
    ‖multiply (rank := rank) (r := r) (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i)‖)

theorem coefficientSize_nonneg : 0 ≤ coefficientSize (rank := rank) (r := r) B hB :=
  Finset.sum_nonneg fun _i _ => Finset.sum_nonneg fun _j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem norm_gradientComponent_le (z : Graph rank r) (j : Fin 4) : ‖gradientComponent j z‖ ≤ ‖z‖ :=
  (ThirdSobolevGraph.norm_component_le _ _ _).trans (ThirdSobolevGraph.norm_gradient_le _ z)

theorem norm_hessianComponent_le (z : Graph rank r) (j i : Fin 4) : ‖hessianComponent j i z‖ ≤ ‖z‖ :=
  (ThirdSobolevGraph.norm_component_le _ _ _).trans
    ((ThirdSobolevGraph.norm_row_le _ _ _).trans (ThirdSobolevGraph.norm_hessian_le _ z))

theorem norm_term_le (z : Graph rank r) (i j : Fin 4) :
    ‖term B hB i j z‖ ≤
      (‖multiply (rank := rank) (r := r) (B i j) (hB i j).continuous‖ +
        ‖multiply (rank := rank) (r := r) (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i)‖)*‖z‖ := by
  change ‖multiply (B i j) (hB i j).continuous (hessianComponent j i z) +
    multiply (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i) (gradientComponent j z)‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add
    (((multiply (B i j) (hB i j).continuous).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_hessianComponent_le z j i) (norm_nonneg _)))
    (((multiply (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_gradientComponent_le z j) (norm_nonneg _)))).trans_eq (by ring))

theorem norm_source_le (z : Graph rank r) : ‖source B hB z‖ ≤ coefficientSize (rank := rank) (r := r) B hB*‖z‖ := by
  change ‖-(∑ i : Fin 4, ∑ j : Fin 4, term B hB i j z)‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ∑ i : Fin 4, ‖∑ j : Fin 4, term B hB i j z‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖term B hB i j z‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,
        (‖multiply (rank := rank) (r := r) (B i j) (hB i j).continuous‖ +
          ‖multiply (rank := rank) (r := r) (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i)‖)*‖z‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_term_le B hB z i j
    _ = _ := by simp only [coefficientSize,Finset.sum_mul]

def offset (i j : Fin 4) (x : Domain) : ℝ := B i j x - if i=j then 1 else 0

include hB in
theorem offset_smooth (i j : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (offset B i j) :=
  (hB i j).sub contDiff_const

include hB in
theorem offset_derivative (x : Domain) (i j k : Fin 4) :
    testDerivative (offset B i j) x k = testDerivative (B i j) x k := by
  unfold testDerivative offset
  rw [fderiv_fun_sub ((hB i j).differentiable (by simp) x) (differentiableAt_const _)]
  rw [(hasFDerivAt_const (if i=j then (1 : ℝ) else 0) x).fderiv]
  simp only [sub_zero]

theorem source_offset (z : Graph rank r) :
    source (offset B) (offset_smooth B hB) z = source B hB z - negativeLaplacian z := by
  apply Lp.ext
  filter_upwards [source_ae (offset B) (offset_smooth B hB) z,source_ae B hB z,
    ThirdNeumannOperator.negativeLaplacian_ae z,Lp.coeFn_sub (source B hB z) (negativeLaplacian z)] with x hE hB0 hΔ hs
  rw [hE,hs]
  change _ = source B hB z x - negativeLaplacian z x
  rw [hB0,hΔ]
  simp only [offset_derivative B hB,offset,sub_smul]
  have hrow (i : Fin 4) :
      (∑ j : Fin 4, ((B i j x • ThirdSobolevGraph.hessian (ball (0 : Domain) r) z x j i -
          (if i=j then (1 : ℝ) else 0) • ThirdSobolevGraph.hessian (ball (0 : Domain) r) z x j i) +
          testDerivative (B i j) x i • ThirdSobolevGraph.gradient (ball (0 : Domain) r) z x j)) =
        (∑ j : Fin 4, (B i j x • ThirdSobolevGraph.hessian (ball (0 : Domain) r) z x j i +
          testDerivative (B i j) x i • ThirdSobolevGraph.gradient (ball (0 : Domain) r) z x j)) -
            ThirdSobolevGraph.hessian (ball (0 : Domain) r) z x i i := by
    simp only [sub_add_eq_add_sub,Finset.sum_sub_distrib]
    congr 1
    simp only [ite_smul,one_smul,zero_smul]
    simp
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib]
  abel

variable (hr : 0 < r) (weight : Domain → ℝ) (hweight : Continuous weight)
  (hn : WeightedThirdNeumannBoundary.NormalAdapted (r := r) B weight)

theorem norm_defect_le :
    ‖WeightedThirdNeumannInverse.defect (rank := rank) hr B hB weight hweight hn‖ ≤
      coefficientSize (rank := rank) (r := r) (offset B) (offset_smooth B hB) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (coefficientSize_nonneg (offset B) (offset_smooth B hB))
  intro z
  change ‖source B hB z.val-negativeLaplacian z.val‖ ≤ _
  rw [← source_offset B hB z.val]
  exact norm_source_le (offset B) (offset_smooth B hB) z.val

theorem inverse_size_le :
    WeightedThirdNeumannInverse.size (rank := rank) hr B hB weight hweight hn ≤
      coefficientSize (rank := rank) (r := r) (offset B) (offset_smooth B hB) *
        ‖ThirdNeumannInverseThree.inverse (rank := rank) hr‖ :=
  mul_le_mul_of_nonneg_right (norm_defect_le B hB hr weight hweight hn)
    (norm_nonneg (ThirdNeumannInverseThree.inverse (rank := rank) hr))

end
end YangMillsUniqueness.Spatial.WeightedThirdNeumannBounds
