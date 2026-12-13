import YangMillsUniqueness.Spatial.CoulombBallSobolev
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction
import YangMillsUniqueness.Analysis.Absorption

/-!
# Nonlinear curvature control for actual small weak Coulomb connections

The Sobolev and Hodge bounds are the proved Euclidean ball estimates.
The nonlinear term is the actual matrix bracket. Smallness is required
of the chosen L4 connection, rather than inferred from curvature alone.
Curvature norms here sum over both ordered spatial indices.
-/

namespace YangMillsUniqueness.Spatial.SmallCoulombBall

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature CoulombBallSobolev WeakCoulombSubtraction
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

/-- The genuine nonlinear estimate before absorption. -/
theorem gradient_le_curvature_add_quadratic (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q))
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) :
    ‖gradientTensor D‖ ≤ ‖curvature a D‖ + 2 * ‖a‖ * ‖a‖ := by
  have he : curlTensor D = curvature a D - bracket (domainMeasure (ball c r)) a a := by
    simp only [curvature, add_sub_cancel_right]
  calc
    _ ≤ ‖curlTensor D‖ := norm_gradient_le_curl c hr q D hw hC
    _ ≤ ‖curvature a D‖ + ‖bracket (domainMeasure (ball c r)) a a‖ := by rw [he]; exact norm_sub_le _ _
    _ ≤ _ := add_le_add_right (norm_bracket_le (domainMeasure (ball c r)) a a) _

/-- The gradient estimate of the small normal Coulomb branch, with
neither a Sobolev nor an elliptic estimate supplied as a premise. -/
theorem norm_gradient_le_curvature (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q))
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (hsmall : 4 * criticalConstant * ‖a‖ ≤ 1) : ‖gradientTensor D‖ ≤ 2 * ‖curvature a D‖ := by
  have hS := norm_valueFour_of_ae_le c hr q D hw hC a ha
  have hmul := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2 * ‖a‖ by positivity)
  have hpre : ‖gradientTensor D‖ ≤ ‖curvature a D‖ + (2 * criticalConstant * ‖a‖) * ‖gradientTensor D‖ := by
    have h := gradient_le_curvature_add_quadratic c hr q D hw hC a
    nlinarith
  exact absorb_half (norm_nonneg _) (by nlinarith) hpre

/-- Full scaled H1/L4 control by the actual curvature, under the explicit
small-connection threshold. -/
theorem small_connection_bounds (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q))
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (hsmall : 4 * criticalConstant * ‖a‖ ≤ 1) :
    ‖gradientTensor D‖ ≤ 2 * ‖curvature a D‖ ∧
    ‖valueTwo q‖ ≤ 16 * r * ‖curvature a D‖ ∧
    ‖a‖ ≤ 2 * criticalConstant * ‖curvature a D‖ := by
  have hG := norm_gradient_le_curvature c hr q D hw hC a ha hsmall
  refine ⟨hG, ?_, ?_⟩
  · have h := (norm_valueTwo_le c hr q D hw hC).trans
      (mul_le_mul_of_nonneg_left hG (show 0 ≤ 8*r by positivity))
    convert h using 1
    ring
  · have h := (norm_valueFour_of_ae_le c hr q D hw hC a ha).trans
      (mul_le_mul_of_nonneg_left hG criticalConstant_nonneg)
    convert h using 1
    ring

theorem scaled_norm_le_curvature (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q))
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (hsmall : 4 * criticalConstant * ‖a‖ ≤ 1) :
    ‖gradientTensor D‖ + r⁻¹ * ‖valueTwo q‖ + ‖a‖ ≤
      2 * (9 + criticalConstant) * ‖curvature a D‖ := by
  obtain ⟨hG, hV, hA⟩ := small_connection_bounds c hr q D hw hC a ha hsmall
  have hV' := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr hr.le)
  have he : r⁻¹ * (16 * r * ‖curvature a D‖) = 16 * ‖curvature a D‖ := by field_simp
  rw [he] at hV'
  nlinarith

/-- Actual weak derivative data and the full normal Coulomb condition
are retained under subtraction. -/
theorem difference_data (c : Domain) (r : ℝ)
    (q v : Values (rank := rank) c r) (D E : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hv : ∀ i, WeakGradient (ball c r) (v i) (E i))
    (hCq : WeakNormalCoulomb (ball c r) (coefficientField q))
    (hCv : WeakNormalCoulomb (ball c r) (coefficientField v)) :
    (∀ i, WeakGradient (ball c r)
      (q i - v i : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
      (D i - E i : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))) ∧
      WeakNormalCoulomb (ball c r) (coefficientField (fun i => q i - v i)) := by
  refine ⟨fun i => weakGradient_lp_sub (q i) (v i) (D i) (E i) (hq i) (hv i),
    weakNormalCoulomb_values_sub q v hCq hCv⟩

/-- The L4 difference has the same actual L2 coefficient representative. -/
theorem difference_ae {c : Domain} {r : ℝ}
    (q v : Values (rank := rank) c r)
    (a b : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (hb : b =ᵐ[domainMeasure (ball c r)] coefficientField v) :
    (a-b : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) =ᵐ[domainMeasure (ball c r)]
      coefficientField (fun i => q i-v i) :=
  ((Lp.coeFn_sub a b).trans (ha.sub hb)).trans (coefficientField_sub_ae q v).symm

/-- The nonlinear difference estimate needed for the strong initial
connection trace, proved from the actual curvature identity and bounds. -/
theorem norm_gradient_difference_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q v : Values (rank := rank) c r) (D E : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hv : ∀ i, WeakGradient (ball c r) (v i) (E i))
    (hCq : WeakNormalCoulomb (ball c r) (coefficientField q))
    (hCv : WeakNormalCoulomb (ball c r) (coefficientField v))
    (a b : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (hb : b =ᵐ[domainMeasure (ball c r)] coefficientField v)
    (hsmall : 4 * criticalConstant * (‖a‖ + ‖b‖) ≤ 1) :
    ‖gradientTensor D - gradientTensor E‖ ≤ 2 * ‖curvature a D - curvature b E‖ := by
  obtain ⟨hw, hC⟩ := difference_data c r q v D E hq hv hCq hCv
  let d := fun i => D i-E i
  have hS := norm_valueFour_of_ae_le c hr (fun i => q i-v i) d hw hC (a-b) (difference_ae q v a b ha hb)
  have h0 := norm_gradient_le_curl c hr (fun i => q i-v i) d hw hC
  have hG : ‖gradientTensor d‖ ≤ ‖curvature a D - curvature b E‖ +
      2 * (‖a‖ + ‖b‖) * ‖a-b‖ := by
    calc
      _ ≤ ‖curlTensor d‖ := h0
      _ ≤ ‖curvature a D - curvature b E‖ +
          ‖bracket (domainMeasure (ball c r)) a a - bracket (domainMeasure (ball c r)) b b‖ := by
        rw [show curlTensor d = _ from curvature_sub a b D E]
        exact norm_sub_le _ _
      _ ≤ _ := add_le_add_right (norm_bracket_diagonal_sub_le (domainMeasure (ball c r)) a b) _
  have hmul := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2*(‖a‖+‖b‖) by positivity)
  have hpre : ‖gradientTensor d‖ ≤ ‖curvature a D-curvature b E‖ +
      (2*criticalConstant*(‖a‖+‖b‖))*‖gradientTensor d‖ := by nlinarith
  have habs := absorb_half (norm_nonneg (gradientTensor d)) (show 2*criticalConstant*(‖a‖+‖b‖) ≤ 1/2 by nlinarith) hpre
  simpa only [d, gradientTensor_sub] using habs

/-- Scaled L2, full gradient and critical L4 stability for two actual
small normal Coulomb connections on the same Euclidean ball. -/
theorem difference_bounds (c : Domain) {r : ℝ} (hr : 0 < r)
    (q v : Values (rank := rank) c r) (D E : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hv : ∀ i, WeakGradient (ball c r) (v i) (E i))
    (hCq : WeakNormalCoulomb (ball c r) (coefficientField q))
    (hCv : WeakNormalCoulomb (ball c r) (coefficientField v))
    (a b : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (hb : b =ᵐ[domainMeasure (ball c r)] coefficientField v)
    (hsmall : 4 * criticalConstant * (‖a‖ + ‖b‖) ≤ 1) :
    ‖gradientTensor D-gradientTensor E‖ ≤ 2 * ‖curvature a D-curvature b E‖ ∧
    ‖valueTwo q-valueTwo v‖ ≤ 16*r*‖curvature a D-curvature b E‖ ∧
    ‖a-b‖ ≤ 2*criticalConstant*‖curvature a D-curvature b E‖ := by
  obtain ⟨hw, hC⟩ := difference_data c r q v D E hq hv hCq hCv
  have hG := norm_gradient_difference_le c hr q v D E hq hv hCq hCv a b ha hb hsmall
  have hV := norm_valueTwo_le c hr (fun i => q i-v i) (fun i => D i-E i) hw hC
  have hS := norm_valueFour_of_ae_le c hr (fun i => q i-v i) (fun i => D i-E i) hw hC (a-b)
    (difference_ae q v a b ha hb)
  have hsub : valueTwo (fun i => q i-v i) = valueTwo q-valueTwo v := HilbertArrayLp.assemble_sub _ 2 q v
  rw [hsub, gradientTensor_sub] at hV
  rw [gradientTensor_sub] at hS
  refine ⟨hG, ?_, ?_⟩
  · have h := hV.trans (mul_le_mul_of_nonneg_left hG (show 0 ≤ 8*r by positivity))
    convert h using 1
    ring
  · have h := hS.trans (mul_le_mul_of_nonneg_left hG criticalConstant_nonneg)
    convert h using 1
    ring

theorem scaled_difference_bound (c : Domain) {r : ℝ} (hr : 0 < r)
    (q v : Values (rank := rank) c r) (D E : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hv : ∀ i, WeakGradient (ball c r) (v i) (E i))
    (hCq : WeakNormalCoulomb (ball c r) (coefficientField q))
    (hCv : WeakNormalCoulomb (ball c r) (coefficientField v))
    (a b : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (hb : b =ᵐ[domainMeasure (ball c r)] coefficientField v)
    (hsmall : 4 * criticalConstant * (‖a‖ + ‖b‖) ≤ 1) :
    ‖gradientTensor D-gradientTensor E‖ + r⁻¹ * ‖valueTwo q-valueTwo v‖ + ‖a-b‖ ≤
      2 * (9+criticalConstant) * ‖curvature a D-curvature b E‖ := by
  obtain ⟨hG, hV, hA⟩ := difference_bounds c hr q v D E hq hv hCq hCv a b ha hb hsmall
  have hV' := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr hr.le)
  have he : r⁻¹ * (16*r*‖curvature a D-curvature b E‖) = 16*‖curvature a D-curvature b E‖ := by field_simp
  rw [he] at hV'
  nlinarith

/-- The small normal Coulomb branch is injective under its actual
curvature map. The conclusion identifies values, weak derivatives and
the L4 representatives. -/
theorem eq_of_curvature_eq (c : Domain) {r : ℝ} (hr : 0 < r)
    (q v : Values (rank := rank) c r) (D E : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hv : ∀ i, WeakGradient (ball c r) (v i) (E i))
    (hCq : WeakNormalCoulomb (ball c r) (coefficientField q))
    (hCv : WeakNormalCoulomb (ball c r) (coefficientField v))
    (a b : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (hb : b =ᵐ[domainMeasure (ball c r)] coefficientField v)
    (hsmall : 4 * criticalConstant * (‖a‖+‖b‖) ≤ 1)
    (hF : curvature a D = curvature b E) : a = b ∧ (∀ i, q i = v i) ∧ (∀ i, D i = E i) := by
  obtain ⟨hG, hV, hA⟩ := difference_bounds c hr q v D E hq hv hCq hCv a b ha hb hsmall
  rw [hF, sub_self, norm_zero, mul_zero] at hG hV hA
  have heG : gradientTensor D = gradientTensor E :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hG (norm_nonneg _)))
  have heV : valueTwo q = valueTwo v :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hV (norm_nonneg _)))
  refine ⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hA (norm_nonneg _))), ?_, ?_⟩
  · intro i
    have h := congrArg ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL
      2 (domainMeasure (ball c r))) heV
    simpa only [valueTwo, HilbertArrayLp.project_assemble] using h
  · intro i
    have h := congrArg ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL
      2 (domainMeasure (ball c r))) heG
    simpa only [gradientTensor, HilbertArrayLp.project_assemble] using h

/-- The single-connection result using the L4 class constructed by the
proved Sobolev theorem, without supplying a representative or membership. -/
theorem constructed_small_connection_bounds (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q))
    (hsmall : 4*criticalConstant*‖valueFour c hr q D hw hC‖ ≤ 1) :
    ‖gradientTensor D‖ ≤ 2*‖curvature (valueFour c hr q D hw hC) D‖ ∧
    ‖valueTwo q‖ ≤ 16*r*‖curvature (valueFour c hr q D hw hC) D‖ ∧
    ‖valueFour c hr q D hw hC‖ ≤ 2*criticalConstant*‖curvature (valueFour c hr q D hw hC) D‖ :=
  small_connection_bounds c hr q D hw hC _ (valueFour_ae c hr q D hw hC) hsmall

end
end YangMillsUniqueness.Spatial.SmallCoulombBall
