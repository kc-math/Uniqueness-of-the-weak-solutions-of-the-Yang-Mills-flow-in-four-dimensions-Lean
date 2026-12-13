import YangMillsUniqueness.Spatial.HilbertArrayLp
import YangMillsUniqueness.Geometry.WeakNormalBallHodge
import YangMillsUniqueness.Reuse.LpCommutator

/-!
# Curvature in the actual Euclidean coefficient norms

Tensor norms sum over both ordered spatial indices. Consequently their
squared norm is twice the squared two-form norm used in the manuscript.
The bracket is the usual matrix commutator and obeys the dimension-free
Holder bound with constant two in these same Euclidean norms.
-/

namespace YangMillsUniqueness.Geometry.HilbertCurvature

noncomputable section
open MeasureTheory Filter Spatial WithLp
open WeakCoulombAlignment WeakNormalBallTrace WeakNormalBallHodge
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {rank : ℕ}

abbrev TensorFiber (rank : ℕ) := PiLp 2 (fun _ : Fin 4 => CoefficientFiber rank)

def bracketFiber (a b : CoefficientFiber rank) : TensorFiber rank :=
  toLp 2 (fun i => toLp 2 (fun j => ⁅a i, b j⁆))

theorem norm_bracketFiber_le (a b : CoefficientFiber rank) :
    ‖bracketFiber a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he : (2 * ‖a‖ * ‖b‖) ^ 2 = ∑ i, ∑ j, (2 * ‖a i‖ * ‖b j‖) ^ 2 := by
    simp only [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [he]
  simp only [bracketFiber, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (Reuse.LpCommutator.norm_commutator_le (a i) (b j))

private def bracketLinear : CoefficientFiber rank →ₗ[ℝ] CoefficientFiber rank →ₗ[ℝ] TensorFiber rank :=
  LinearMap.mk₂ ℝ bracketFiber
    (by intro a b c; ext i j; simp only [bracketFiber, PiLp.toLp_apply, PiLp.add_apply,
      ← Reuse.realCommutator_apply, map_add, add_apply])
    (by intro s a b; ext i j; simp only [bracketFiber, PiLp.toLp_apply, PiLp.smul_apply,
      ← Reuse.realCommutator_apply, map_smul, smul_apply])
    (by intro a b c; ext i j; simp only [bracketFiber, PiLp.toLp_apply, PiLp.add_apply,
      ← Reuse.realCommutator_apply, map_add])
    (by intro s a b; ext i j; simp only [bracketFiber, PiLp.toLp_apply, PiLp.smul_apply,
      ← Reuse.realCommutator_apply, map_smul])

def bracketBilin : CoefficientFiber rank →L[ℝ] CoefficientFiber rank →L[ℝ] TensorFiber rank :=
  bracketLinear.mkContinuous₂ 2 norm_bracketFiber_le

theorem norm_bracketBilin_le : ‖bracketBilin (rank := rank)‖ ≤ 2 :=
  bracketLinear.mkContinuous₂_norm_le (by norm_num) norm_bracketFiber_le

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def bracket : Lp (CoefficientFiber rank) 4 μ →L[ℝ]
    Lp (CoefficientFiber rank) 4 μ →L[ℝ] Lp (TensorFiber rank) 2 μ :=
  bracketBilin.holderL μ 4 4 2

theorem bracket_ae (a b : Lp (CoefficientFiber rank) 4 μ) :
    bracket μ a b =ᵐ[μ] fun x => bracketFiber (a x) (b x) :=
  (bracketBilin (rank := rank)).coeFn_holder (r := 2) a b

theorem norm_bracket_le (a b : Lp (CoefficientFiber rank) 4 μ) :
    ‖bracket μ a b‖ ≤ 2 * ‖a‖ * ‖b‖ :=
  ((bracketBilin (rank := rank)).norm_holder_apply_apply_le a b).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right norm_bracketBilin_le (norm_nonneg a)) (norm_nonneg b))

theorem norm_bracket_diagonal_sub_le (a b : Lp (CoefficientFiber rank) 4 μ) :
    ‖bracket μ a a - bracket μ b b‖ ≤ 2 * (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have he : bracket μ a a - bracket μ b b = bracket μ (a-b) a + bracket μ b (a-b) := by
    simp only [map_sub, sub_apply]
    abel
  rw [he]
  have h := (norm_add_le _ _).trans (add_le_add (norm_bracket_le μ (a-b) a) (norm_bracket_le μ b (a-b)))
  convert h using 1
  ring

/-- Exact conversion from the full ordered tensor norm to the paper's
two-form energy convention. -/
theorem norm_tensor_sq_eq_twice_form_energy (F : Lp (TensorFiber rank) 2 μ)
    (f : Ω → Fin 4 → Fin 4 → MatrixFiber rank)
    (hF : F =ᵐ[μ] fun x => toLp 2 (fun i => toLp 2 (f x i))) :
    ‖F‖ ^ 2 = 2 * ∫ x, CoordinateCurvature.twoFormNormSq (f x) ∂μ := by
  calc
    _ = ∫ x, ‖F x‖ ^ 2 ∂μ := HilbertArrayLp.norm_sq_eq_integral μ F
    _ = ∫ x, 2 * CoordinateCurvature.twoFormNormSq (f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      simp only [hx, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, CoordinateCurvature.twoFormNormSq]
      ring
    _ = _ := integral_const_mul _ _

variable {c : Domain} {r : ℝ}

def gradientTensor (D : Gradients (rank := rank) c r) :
    Lp (TensorFiber rank) 2 (domainMeasure (Metric.ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (Metric.ball c r)) 2 D

def curlTensor (D : Gradients (rank := rank) c r) :
    Lp (TensorFiber rank) 2 (domainMeasure (Metric.ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (Metric.ball c r)) 2 (fun i =>
    HilbertArrayLp.assemble (domainMeasure (Metric.ball c r)) 2 (fun j => curlCoefficient D i j))

theorem curlTensor_ae (D : Gradients (rank := rank) c r) :
    curlTensor D =ᵐ[domainMeasure (Metric.ball c r)] fun x =>
      toLp 2 (fun i => toLp 2 (fun j => curlCoefficient D i j x)) := by
  have hi := fun i => HilbertArrayLp.assemble_ae (domainMeasure (Metric.ball c r)) 2
    (fun j => curlCoefficient D i j)
  have ho : curlTensor D =ᵐ[domainMeasure (Metric.ball c r)] fun x =>
      toLp 2 (fun i => HilbertArrayLp.assemble (domainMeasure (Metric.ball c r)) 2
        (fun j => curlCoefficient D i j) x) := HilbertArrayLp.assemble_ae _ 2 _
  filter_upwards [ho, ae_all_iff.mpr hi] with x hx hall
  rw [hx]
  apply PiLp.ext
  intro i
  exact hall i

theorem curlCoefficient_ae_raw (D : Gradients (rank := rank) c r) (i j : Fin 4) :
    curlCoefficient D i j =ᵐ[domainMeasure (Metric.ball c r)] fun x => D j x i-D i x j := by
  filter_upwards [Lp.coeFn_sub (WeakSobolevClosed.coefficientProjection (Metric.ball c r) i (D j))
    (WeakSobolevClosed.coefficientProjection (Metric.ball c r) j (D i)),
    WeakSobolevClosed.coefficientProjection_ae (Metric.ball c r) i (D j),
    WeakSobolevClosed.coefficientProjection_ae (Metric.ball c r) j (D i)] with x hx hi hj
  change ((WeakSobolevClosed.coefficientProjection (Metric.ball c r) i (D j) -
    WeakSobolevClosed.coefficientProjection (Metric.ball c r) j (D i)) :
      Lp (MatrixFiber rank) 2 (domainMeasure (Metric.ball c r))) x = _
  rw [hx]
  change WeakSobolevClosed.coefficientProjection (Metric.ball c r) i (D j) x -
    WeakSobolevClosed.coefficientProjection (Metric.ball c r) j (D i) x = _
  rw [hi, hj]

theorem norm_gradientTensor_sq (D : Gradients (rank := rank) c r) :
    ‖gradientTensor D‖ ^ 2 = gradientEnergy D := HilbertArrayLp.norm_assemble_two_sq _ D

theorem norm_curlTensor_sq (D : Gradients (rank := rank) c r) :
    ‖curlTensor D‖ ^ 2 = 2 * curlEnergy D := by
  simp only [curlTensor, HilbertArrayLp.norm_assemble_two_sq, curlEnergy]
  ring

theorem gradientTensor_sub (D E : Gradients (rank := rank) c r) :
    gradientTensor (fun i => D i - E i) = gradientTensor D - gradientTensor E :=
  HilbertArrayLp.assemble_sub _ 2 D E

theorem curlTensor_sub (D E : Gradients (rank := rank) c r) :
    curlTensor (fun i => D i - E i) = curlTensor D - curlTensor E := by
  have he (i j : Fin 4) : curlCoefficient (fun k => D k - E k) i j =
      curlCoefficient D i j - curlCoefficient E i j := by
    simp only [curlCoefficient, map_sub]
    abel
  simp only [curlTensor, he, HilbertArrayLp.assemble_sub]

/-- The actual curvature polynomial of L4 values and their weak L2
derivative data, in the Euclidean tensor norm. -/
def curvature (a : Lp (CoefficientFiber rank) 4 (domainMeasure (Metric.ball c r)))
    (D : Gradients (rank := rank) c r) : Lp (TensorFiber rank) 2 (domainMeasure (Metric.ball c r)) :=
  curlTensor D + bracket (domainMeasure (Metric.ball c r)) a a

/-- The curvature class has exactly the genuine matrix coefficient
formula in terms of its supplied actual weak derivatives. -/
theorem curvature_ae_components (a : Lp (CoefficientFiber rank) 4 (domainMeasure (Metric.ball c r)))
    (D : Gradients (rank := rank) c r) :
    ∀ᵐ x ∂domainMeasure (Metric.ball c r), ∀ i j,
      curvature a D x i j = D j x i - D i x j + ⁅a x i, a x j⁆ := by
  have hc := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => curlCoefficient_ae_raw D i j))
  have ha : curvature a D =ᵐ[domainMeasure (Metric.ball c r)] fun x =>
      curlTensor D x + bracket (domainMeasure (Metric.ball c r)) a a x :=
    Lp.coeFn_add _ _
  filter_upwards [ha, curlTensor_ae D, bracket_ae (domainMeasure (Metric.ball c r)) a a, hc]
    with x hx hcurl hbr hraw
  intro i j
  rw [hx, hcurl, hbr]
  simp only [PiLp.add_apply, PiLp.toLp_apply, bracketFiber, hraw i j]

/-- Agreement with the actual coordinate curvature when values and
derivatives are represented by the corresponding coordinate functions. -/
theorem curvature_ae_coordinate (A : MatrixConnection rank)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (Metric.ball c r)))
    (D : Gradients (rank := rank) c r)
    (ha : a =ᵐ[domainMeasure (Metric.ball c r)] fun x => toLp 2 (A x))
    (hD : ∀ i, D i =ᵐ[domainMeasure (Metric.ball c r)] Spatial.BallPoincare.coordinateGradient (fun x => A x i)) :
    ∀ᵐ x ∂domainMeasure (Metric.ball c r), ∀ i j,
      curvature a D x i j = CoordinateCurvature.curvature A x i j := by
  filter_upwards [curvature_ae_components a D, ha, ae_all_iff.mpr hD] with x hx hv hd
  intro i j
  rw [hx i j, hv, hd i, hd j]
  rfl

theorem curvature_sub (a b : Lp (CoefficientFiber rank) 4 (domainMeasure (Metric.ball c r)))
    (D E : Gradients (rank := rank) c r) :
    curlTensor (fun i => D i - E i) = curvature a D - curvature b E -
      (bracket (domainMeasure (Metric.ball c r)) a a - bracket (domainMeasure (Metric.ball c r)) b b) := by
  rw [curlTensor_sub]
  simp only [curvature]
  abel

end
end YangMillsUniqueness.Geometry.HilbertCurvature
