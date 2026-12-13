import YangMillsUniqueness.Gauge.GaugeHessian
import YangMillsUniqueness.Spatial.CoulombBallSobolev

/-!
# H2 orthogonal gauge regularity between actual H1 connections

Every weak first-order gauge relation between two genuine H1 connection
forms on a four-ball has an actual L4 first derivative and L2 second
weak derivatives. The construction uses the proved critical Sobolev
embedding and matrix product rules, not an elliptic regularity contract.
No Coulomb or smallness assumption is needed for this implication.
-/

namespace YangMillsUniqueness.Gauge.H1GaugeRegularity

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

/-- Second weak derivatives and quantitative H2 control are conclusions
of the actual first-order gauge relation. The H1 connection hypotheses
here are not a construction of a small H1 Coulomb representative. -/
theorem exists_secondWeakGradient (hr : 0 < r)
    (q v : Values (rank := rank) c r) (D B : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hv : ∀ i, WeakGradient (ball c r) (v i) (B i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hwS : WeakGradient (ball c r) S E)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x) = 1)
    (hg : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, E x i = S x*v i x-q i x*S x) :
    ∃ (E₄ : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
      (H : Gradients (rank := rank) c r),
      E₄ =ᵐ[domainMeasure (ball c r)] E ∧
      ‖E₄‖ ≤ ‖WeakConnectionSobolev.valueFour c hr v B hv‖+‖WeakConnectionSobolev.valueFour c hr q D hq‖ ∧
      (∀ i, WeakGradient (ball c r) (fun x => E x i) (H i)) ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i j,
        H i x j = (E x j*v i x+S x*B i x j)-(D i x j*S x+q i x*E x j)) ∧
      ‖HilbertCurvature.gradientTensor H‖ ≤
        2*(‖HilbertCurvature.gradientTensor B‖+‖HilbertCurvature.gradientTensor D‖)+
        4*(‖WeakConnectionSobolev.valueFour c hr v B hv‖+‖WeakConnectionSobolev.valueFour c hr q D hq‖)^2 := by
  let A := WeakConnectionSobolev.valueFour c hr q D hq
  let a := WeakConnectionSobolev.valueFour c hr v B hv
  have hA : A =ᵐ[domainMeasure (ball c r)] coefficientField q := WeakConnectionSobolev.valueFour_ae c hr q D hq
  have ha : a =ᵐ[domainMeasure (ball c r)] coefficientField v := WeakConnectionSobolev.valueFour_ae c hr v B hv
  let E₄ := GaugeHessian.gradientFour S hS A a
  let H : Gradients (rank := rank) c r := GaugeHessian.hessian S hS E₄ A a D B
  have hE : E₄ =ᵐ[domainMeasure (ball c r)] E := GaugeHessian.gradientFour_ae S hS q v A a hA ha E hg
  have hn : ‖E₄‖ ≤ ‖a‖+‖A‖ := GaugeHessian.norm_gradientFour_le S hS A a
  have hweak : ∀ i, WeakGradient (ball c r) (fun x => E x i) (H i) :=
    GaugeHessian.weakGradient_hessian S hS hr q v D B hq hv E hwS A a hA ha hg
  have hformula : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i j,
      H i x j = (E x j*v i x+S x*B i x j)-(D i x j*S x+q i x*E x j) := by
    filter_upwards [ae_all_iff.mpr (fun i => GaugeHessian.hessian_ae S hS E₄ A a D B i), hE, hA, ha]
      with x hH hEx hAx hax
    intro i j
    change ∀ i, ∀ j, H i x j = _ at hH
    rw [hH i j, hEx, hAx, hax]
    rfl
  have hsum : (∑ i, ‖H i‖) ≤
      (∑ i, ‖B i‖)+(∑ i, ‖D i‖)+4*(‖E₄‖*(‖a‖+‖A‖)) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => GaugeHessian.norm_hessian_le S hS E₄ A a D B i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] using h
  have hbound : ‖HilbertCurvature.gradientTensor H‖ ≤
      2*(‖HilbertCurvature.gradientTensor B‖+‖HilbertCurvature.gradientTensor D‖)+4*(‖a‖+‖A‖)^2 := by
    have hG := (HilbertArrayLp.norm_assemble_le_sum (domainMeasure (ball c r)) 2 H).trans hsum
    have hB := CoulombBallSobolev.sum_gradient_norm_le B
    have hD := CoulombBallSobolev.sum_gradient_norm_le D
    have hp := mul_le_mul_of_nonneg_right hn (show 0 ≤ ‖a‖+‖A‖ by positivity)
    change ‖HilbertCurvature.gradientTensor H‖ ≤ _ at hG
    nlinarith
  exact ⟨E₄, H, hE, hn, hweak, hformula, hbound⟩

end
end YangMillsUniqueness.Gauge.H1GaugeRegularity
