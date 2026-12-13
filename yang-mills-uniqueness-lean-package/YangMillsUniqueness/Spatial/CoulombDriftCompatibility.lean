import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment
import YangMillsUniqueness.Spatial.WeakNeumannSolver

/-!
# The actual critical drift preserves Neumann integral compatibility

The finite Euclidean commutator contraction has bilinear norm at most two.
Holder constructs its actual L2 class from two coefficient L4 classes.
Testing a genuine weak normal Coulomb field with the fixed linear map
u -> [v,u^T] proves that the drift has zero matrix integral. Neither
coefficient skewness nor smoothness of the potential is required.
-/

namespace YangMillsUniqueness.Spatial.CoulombDriftCompatibility
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {rank : ℕ}

def pointwise (a D : CoefficientFiber rank) : MatrixFiber rank := ∑ i : Fin 4, ⁅a i,D i⁆

theorem norm_pointwise_le (a D : CoefficientFiber rank) : ‖pointwise a D‖ ≤ 2*‖a‖*‖D‖ := by
  have hcs : (∑ i : Fin 4, ‖a i‖*‖D i‖) ≤ ‖a‖*‖D‖ := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)).mp
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖D i‖)
  calc
    _ ≤ ∑ i : Fin 4, ‖⁅a i,D i⁆‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, 2*‖a i‖*‖D i‖ := Finset.sum_le_sum fun i _ => Reuse.LpCommutator.norm_commutator_le _ _
    _ = 2*(∑ i : Fin 4, ‖a i‖*‖D i‖) := by simp only [mul_assoc, Finset.mul_sum]
    _ ≤ 2*(‖a‖*‖D‖) := mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = _ := by ring

private def contractionLinear : CoefficientFiber rank →ₗ[ℝ] CoefficientFiber rank →ₗ[ℝ] MatrixFiber rank :=
  LinearMap.mk₂ ℝ pointwise
    (by intro a b D; simp only [pointwise, PiLp.add_apply, Ring.lie_def, add_mul, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]; abel)
    (by intro s a D; simp only [pointwise, PiLp.smul_apply, Ring.lie_def,
      Reuse.real_smul_mul, Reuse.mul_real_smul, smul_sub, Finset.smul_sum])
    (by intro a D E; simp only [pointwise, PiLp.add_apply, Ring.lie_def, add_mul, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]; abel)
    (by intro s a D; simp only [pointwise, PiLp.smul_apply, Ring.lie_def,
      Reuse.real_smul_mul, Reuse.mul_real_smul, smul_sub, Finset.smul_sum])

def contractionBilin : CoefficientFiber rank →L[ℝ] CoefficientFiber rank →L[ℝ] MatrixFiber rank :=
  contractionLinear.mkContinuous₂ 2 norm_pointwise_le

@[simp] theorem contractionBilin_apply (a D : CoefficientFiber rank) : contractionBilin a D = pointwise a D := rfl

theorem norm_contractionBilin_le : ‖contractionBilin (rank := rank)‖ ≤ 2 :=
  contractionLinear.mkContinuous₂_norm_le (by norm_num) norm_pointwise_le

section Holder
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def contraction : Lp (CoefficientFiber rank) 4 μ →L[ℝ] Lp (CoefficientFiber rank) 4 μ →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
  (contractionBilin (rank := rank)).holderL μ 4 4 2

theorem contraction_ae (a D : Lp (CoefficientFiber rank) 4 μ) :
    contraction μ a D =ᵐ[μ] fun x => pointwise (a x) (D x) :=
  (contractionBilin (rank := rank)).coeFn_holder (r := 2) a D

theorem norm_contraction_le (a D : Lp (CoefficientFiber rank) 4 μ) :
    ‖contraction μ a D‖ ≤ 2*‖a‖*‖D‖ :=
  ((contractionBilin (rank := rank)).norm_holder_apply_apply_le (r := 2) a D).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right norm_contractionBilin_le (norm_nonneg a)) (norm_nonneg D))

end Holder

def testMap (v : MatrixFiber rank) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  (Reuse.realCommutator v).comp MatrixFiber.transposeL

@[simp] theorem testMap_apply (v u : MatrixFiber rank) : testMap v u = ⁅v,MatrixFiber.transpose u⁆ := rfl

theorem commutator_inner (a d v : MatrixFiber rank) :
    inner ℝ ⁅a,d⁆ v = inner ℝ a (testMap v d) := by
  rw [testMap_apply, Ring.lie_def, Ring.lie_def, inner_sub_left, inner_sub_right,
    MatrixFiber.inner_mul_right a d v, MatrixFiber.inner_mul_left d a v]

theorem contraction_inner (a D : CoefficientFiber rank) (v : MatrixFiber rank) :
    inner ℝ (pointwise a D) v = inner ℝ a (mapCoefficients (testMap v) D) := by
  simp only [pointwise, sum_inner, PiLp.inner_apply, mapCoefficients_apply]
  exact Finset.sum_congr rfl fun i _ => commutator_inner (a i) (D i) v

theorem integral_contraction_eq_zero (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (a D4 : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (u : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D2 : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hu : WeakGradient U u D2)
    (hD : D4 =ᵐ[domainMeasure U] D2)
    (ha : WeakNormalCoulomb U a) :
    (∫ x, contraction (domainMeasure U) a D4 x ∂domainMeasure U) = 0 := by
  apply ext_inner_left ℝ
  intro v
  have htest : SobolevTest U u D2 := ⟨Lp.memLp u,Lp.memLp D2,hu⟩
  have hmap := htest.map U (testMap v)
  have ha2 : MemLp a 2 (domainMeasure U) := (Lp.memLp a).mono_exponent (by norm_num)
  have hi : Integrable (fun x => inner ℝ (a x) (mapCoefficients (testMap v) (D2 x))) (domainMeasure U) :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 ha2 hmap.gradient_memLp)
  have hz := ha _ _ hmap hi
  have hci := (Lp.memLp (contraction (domainMeasure U) a D4)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc
    _ = ∫ x, inner ℝ v (contraction (domainMeasure U) a D4 x) ∂domainMeasure U :=
      ((innerSL ℝ v).integral_comp_comm hci).symm
    _ = ∫ x, inner ℝ (a x) (mapCoefficients (testMap v) (D2 x)) ∂domainMeasure U := by
      apply integral_congr_ae
      filter_upwards [contraction_ae (domainMeasure U) a D4,hD] with x hc hd
      rw [hc,hd,real_inner_comm,contraction_inner]
    _ = _ := by rw [hz,inner_zero_right]

end
end YangMillsUniqueness.Spatial.CoulombDriftCompatibility
