import YangMillsUniqueness.Geometry.HilbertCurvature
import YangMillsUniqueness.Spatial.SmoothBallSobolev

/-!
# Actual critical and Hodge bounds for weak normal Coulomb one-forms

The L4 representative is constructed from the proved critical estimate
and the proved zero coefficient means. All coefficient and derivative
norms are Euclidean L2 norms. The universal constant is explicit in terms
of the already proved ball Sobolev constant.
-/

namespace YangMillsUniqueness.Spatial.CoulombBallSobolev

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakNormalBallCharacterization
open WeakNormalBallHodge HilbertCurvature
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

/-- A finite universal constant independent of center, radius and rank. -/
def criticalConstant : ℝ := 34 * (SmoothBallSobolev.smoothConstant : ℝ)

theorem criticalConstant_nonneg : 0 ≤ criticalConstant := by
  exact mul_nonneg (by norm_num) SmoothBallSobolev.smoothConstant.coe_nonneg

def valueTwo {c : Domain} {r : ℝ} (q : Values (rank := rank) c r) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) := HilbertArrayLp.assemble _ 2 q

theorem valueTwo_ae {c : Domain} {r : ℝ} (q : Values (rank := rank) c r) :
    valueTwo q =ᵐ[domainMeasure (ball c r)] coefficientField q := HilbertArrayLp.assemble_ae _ 2 q

theorem coefficient_memLp_four (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) (i : Fin 4) :
    MemLp (q i) 4 (domainMeasure (ball c r)) :=
  (SmoothBallSobolev.strongCriticalBound_ball rank c hr (q i) (D i) (hw i)
    (integral_coefficient_eq_zero c r q hC i)).1

def coefficientFour (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) (i : Fin 4) :
    Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  (coefficient_memLp_four c hr q D hw hC i).toLp (q i)

theorem coefficientFour_ae (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) (i : Fin 4) :
    coefficientFour c hr q D hw hC i =ᵐ[domainMeasure (ball c r)] q i :=
  (coefficient_memLp_four c hr q D hw hC i).coeFn_toLp

theorem norm_coefficientFour_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) (i : Fin 4) :
    ‖coefficientFour c hr q D hw hC i‖ ≤ 17 * (SmoothBallSobolev.smoothConstant : ℝ) * ‖D i‖ := by
  rw [coefficientFour, Lp.norm_toLp]
  exact (SmoothBallSobolev.strongCriticalBound_ball rank c hr (q i) (D i) (hw i)
    (integral_coefficient_eq_zero c r q hC i)).2

/-- The actual L4 one-form, constructed from its weak L2 graph data. -/
def valueFour (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) :
    Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble _ 4 (coefficientFour c hr q D hw hC)

theorem valueFour_ae (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) :
    valueFour c hr q D hw hC =ᵐ[domainMeasure (ball c r)] coefficientField q := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 4 (coefficientFour c hr q D hw hC),
    ae_all_iff.mpr (coefficientFour_ae c hr q D hw hC)] with x hx hall
  rw [show valueFour c hr q D hw hC = HilbertArrayLp.assemble _ 4 (coefficientFour c hr q D hw hC) from rfl, hx]
  exact PiLp.ext hall

theorem sum_gradient_norm_le {c : Domain} {r : ℝ} (D : Gradients (rank := rank) c r) :
    (∑ i, ‖D i‖) ≤ 2 * ‖gradientTensor D‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ)) (fun i => ‖D i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at h
  have he := norm_gradientTensor_sq D
  change ‖gradientTensor D‖ ^ 2 = ∑ i, ‖D i‖ ^ 2 at he
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => norm_nonneg (D i))) (by positivity)).mp
  nlinarith

theorem norm_valueFour_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) :
    ‖valueFour c hr q D hw hC‖ ≤ criticalConstant * ‖gradientTensor D‖ := by
  calc
    _ ≤ ∑ i, ‖coefficientFour c hr q D hw hC i‖ := HilbertArrayLp.norm_assemble_le_sum _ 4 _
    _ ≤ ∑ i, (17 * (SmoothBallSobolev.smoothConstant : ℝ)) * ‖D i‖ :=
      Finset.sum_le_sum fun i _ => norm_coefficientFour_le c hr q D hw hC i
    _ = (17 * (SmoothBallSobolev.smoothConstant : ℝ)) * ∑ i, ‖D i‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ (17 * (SmoothBallSobolev.smoothConstant : ℝ)) * (2 * ‖gradientTensor D‖) :=
      mul_le_mul_of_nonneg_left (sum_gradient_norm_le D) (by positivity)
    _ = _ := by rw [criticalConstant]; ring

theorem norm_valueFour_of_ae_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q))
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q) : ‖a‖ ≤ criticalConstant * ‖gradientTensor D‖ := by
  have he : a = valueFour c hr q D hw hC := Lp.ext (ha.trans (valueFour_ae c hr q D hw hC).symm)
  rw [he]
  exact norm_valueFour_le c hr q D hw hC

theorem norm_valueTwo_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) : ‖valueTwo q‖ ≤ 8 * r * ‖gradientTensor D‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [valueTwo, HilbertArrayLp.norm_assemble_two_sq, mul_pow, mul_pow, norm_gradientTensor_sq,
    gradientEnergy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (coefficient_norm_le c hr q D hw hC i)
  simpa only [mul_pow, mul_assoc] using h

theorem norm_gradient_le_curl (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) : ‖gradientTensor D‖ ≤ ‖curlTensor D‖ := by
  have hg : ‖gradientTensor D‖ ^ 2 ≤ curlEnergy D := by
    rw [norm_gradientTensor_sq]
    exact gradientEnergy_le_curl_of_weakNormalCoulomb c hr q D hw hC
  have hc := norm_curlTensor_sq D
  have hs : ‖gradientTensor D‖ ^ 2 ≤ ‖curlTensor D‖ ^ 2 := by
    nlinarith [sq_nonneg ‖curlTensor D‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

end
end YangMillsUniqueness.Spatial.CoulombBallSobolev
