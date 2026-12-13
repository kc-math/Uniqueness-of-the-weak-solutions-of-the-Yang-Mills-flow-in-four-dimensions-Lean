import YangMillsUniqueness.Spatial.C2ChartOneForm
import YangMillsUniqueness.Spatial.CompactScalarGradient

/-! Actual two-Jacobian coefficient multipliers for two-forms in smooth
chart windows. Their weak product rules will retain both Hessian terms.
The value action is the SAME already constructed covariant two-tensor
action, with its actual preservation of antisymmetry. -/

namespace YangMillsUniqueness.Spatial.SmoothChartTwoFormCoefficients
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
variable (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)

include hSmooth in
theorem jacobian_smooth (i a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => jacobian w x i a) w.chart.source := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ w.chart) w.chart.source := by
    intro x hx
    exact ((hSmooth.contDiffAt (w.chart.open_source.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).contDiff.comp_contDiffOn
    (hd.clm_apply contDiffOn_const)

def coefficient (i k a b : Fin 4) (x : Domain) : ℝ := jacobian w x i a*jacobian w x k b

include hSmooth in
theorem coefficient_smooth (i k a b : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (coefficient w i k a b) w.chart.source :=
  (jacobian_smooth w hSmooth i a).mul (jacobian_smooth w hSmooth k b)

include hSmooth in
theorem coefficient_derivative {x : Domain} (hx : x∈w.chart.source) (i k a b j : Fin 4) :
    testDerivative (coefficient w i k a b) x j=
      hessian w x i j a*jacobian w x k b+jacobian w x i a*hessian w x k j b := by
  have hi := ((jacobian_smooth w hSmooth i a).contDiffAt (w.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hk := ((jacobian_smooth w hSmooth k b).contDiffAt (w.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  change (fderiv ℝ (fun y => jacobian w y i a*jacobian w y k b) x) (EuclideanSpace.single j 1)=_
  rw [fderiv_fun_mul hi hk]
  simp only [add_apply,smul_apply,smul_eq_mul,hessian]
  ring

theorem principal_skew {rank : ℕ} (J : Jacobian) (F : TensorFiber rank)
    (hF : ∀ a b,F a b=-(F b a)) (i k : Fin 4) : principal J F i k=-(principal J F k i) := by
  rw [principal_apply,principal_apply]
  calc
    _ = ∑ a : Fin 4,∑ b : Fin 4,-((J k b*J i a) • F b a) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [hF a b,smul_neg,mul_comm (J i a) (J k b)]
    _ = -(∑ a : Fin 4,∑ b : Fin 4,(J k b*J i a) • F b a) := by simp only [Finset.sum_neg_distrib]
    _ = _ := congrArg Neg.neg Finset.sum_comm

end
end YangMillsUniqueness.Spatial.SmoothChartTwoFormCoefficients
