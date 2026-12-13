import YangMillsUniqueness.Spatial.NonlinearCoulombGeometric
import YangMillsUniqueness.Spatial.ThirdSobolevAlgebra

/-!
# Actual zero Neumann trace is preserved by products and exponentiation

The weighted full H1 Green identities identify the product boundary
condition without assuming a product rule for boundary traces. The
canonical normal trace is a continuous linear map on the actual W2,3
graph, so the genuine exponential series retains its zero normal trace.
No mean-zero condition is asserted for products or exponentials.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevNormalAlgebra
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdNeumannOperator
open NonlinearCoulombGeometric
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

theorem gradient_product_two (u v : Graph rank r) :
    gradientTwo (ThirdSobolevProductWeak.product 0 hr u v) = rightFlux hr u v+leftFlux hr u v := by
  apply Lp.ext
  filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
      (gradient (ball (0 : Domain) r) (ThirdSobolevProductWeak.product 0 hr u v)),
    ThirdSobolevProductData.gradientProduct_ae 0 hr u v,rightFlux_ae hr u v,leftFlux_ae hr u v,
    Lp.coeFn_add (rightFlux hr u v) (leftFlux hr u v)] with x hl hp hR hL ha
  change _ = (rightFlux hr u v+leftFlux hr u v) x
  rw [ha]
  change gradientTwo (ThirdSobolevProductWeak.product 0 hr u v) x = _
  change (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
    (gradient (ball (0 : Domain) r) (ThirdSobolevProductWeak.product 0 hr u v))) x = _
  rw [hl]
  change ThirdSobolevProductData.gradientProduct (rank := rank) 0 hr u v x = _
  apply PiLp.ext
  intro i
  exact (hp i).trans (congrArg₂ (· + ·) (hR i) (hL i)).symm

theorem laplacian_product_three (u v : Graph rank r) :
    -negativeLaplacian (ThirdSobolevProductWeak.product 0 hr u v) = rightSource hr u v+leftSource hr u v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg (negativeLaplacian (ThirdSobolevProductWeak.product 0 hr u v)),
    negativeLaplacian_ae (ThirdSobolevProductWeak.product 0 hr u v),
    ThirdSobolevProductData.hessianProduct_ae 0 hr u v,
    Lp.coeFn_add (rightSource hr u v) (leftSource hr u v),rightSource_ae hr u v,leftSource_ae hr u v]
    with x hn hΔ hH ha hR hL
  rw [hn]
  change -negativeLaplacian (ThirdSobolevProductWeak.product 0 hr u v) x = _
  rw [hΔ,neg_neg,ha]
  change _ = rightSource hr u v x+leftSource hr u v x
  rw [hR,hL,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ThirdSobolevProductData.hessianProduct (rank := rank) 0 hr u v x i i = _
  rw [hH i i]
  abel

theorem normal_product_zero (u v : Graph rank r) (hu : normal hr u=0) (hv : normal hr v=0) :
    normal hr (ThirdSobolevProductWeak.product 0 hr u v) = 0 := by
  let p := ThirdSobolevProductWeak.product 0 hr u v
  rw [normal_apply]
  apply InhomogeneousNormalBallTrace.normalTrace_eq_zero_of_divergence_pairing 0 hr
    _ _ (weak_row_two p) _ (divergence_eq p)
  intro w
  rw [gradientPairing_eq,gradient_product_two,inner_add_left,inner_neg_left,neg_neg]
  have hR := right_pairing_zero hr u v hu w
  have hL := left_pairing_zero hr u v hv w
  have hsrc : -FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian p) =
      FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (rightSource hr u v) +
        FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (leftSource hr u v) := by
    rw [← map_neg,laplacian_product_three,map_add]
  have hi := congrArg (fun f => inner ℝ f (SobolevTraceLinear.graphValue w)) hsrc
  rw [inner_neg_left,inner_add_left] at hi
  linarith

theorem normal_unit_zero : normal (rank := rank) hr (ThirdSobolevAlgebra.unit (0 : Domain) (r := r)) = 0 := by
  have hz (i : Fin 4) : derivativeGraph i (ThirdSobolevAlgebra.unit (rank := rank) (0 : Domain) (r := r)) = 0 := by
    apply Subtype.ext
    change WithLp.toLp 2 (derivativeValueTwo i (ThirdSobolevAlgebra.unit (0 : Domain)),
      hessianRowTwo i (ThirdSobolevAlgebra.unit (0 : Domain))) = 0
    simp only [derivativeValueTwo,hessianRowTwo,ContinuousLinearMap.comp_apply,ThirdSobolevAlgebra.unit,
      ThirdSobolevExt.gradient_constant,ThirdSobolevExt.hessian_constant,map_zero]
    rfl
  simp only [normal,sum_apply,ContinuousLinearMap.comp_apply,hz,map_zero,Finset.sum_const_zero]

theorem normal_power_zero (u : Graph rank r) (hu : normal hr u=0) (n : ℕ) :
    normal hr (ThirdSobolevAlgebra.power 0 hr u n)=0 := by
  induction n with
  | zero => simpa only [ThirdSobolevAlgebra.power_zero] using normal_unit_zero (rank := rank) hr
  | succ n hn =>
    rw [ThirdSobolevAlgebra.power_succ]
    exact normal_product_zero hr _ _ hn hu

theorem normal_exponential_zero (u : Graph rank r) (hu : normal hr u=0) :
    normal hr (ThirdSobolevAlgebra.exponential 0 hr u)=0 := by
  have hlim := ((normal (rank := rank) hr).continuous.tendsto _).comp
    (ThirdSobolevAlgebra.exponential_hasSum 0 hr u).tendsto_sum_nat
  have hz (n : ℕ) : normal hr (∑ k ∈ Finset.range n,
      (k.factorial⁻¹ : ℝ) • ThirdSobolevAlgebra.power 0 hr u k)=0 := by
    simp only [map_sum,map_smul,normal_power_zero hr u hu,smul_zero,Finset.sum_const_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz n).symm))

theorem normal_exponential_neumann (u : ThirdNeumannOperator.Space rank hr) :
    normal hr (ThirdSobolevAlgebra.exponential 0 hr u.val)=0 :=
  normal_exponential_zero hr u.val (ThirdNeumannOperator.normal_eq_zero hr u)

end
end YangMillsUniqueness.Spatial.ThirdSobolevNormalAlgebra
