import YangMillsUniqueness.Spatial.NonlinearCoulombData

/-!
# Analytic nonlinear Coulomb expression in actual L3

The expression uses genuine derivatives of the same actual exponential
fields. Its analyticity is a theorem on the full original W2,3 space.
Its identification with the weak divergence of the gauge action, and
boundary/compatibility restrictions, are separate statements.
-/

namespace YangMillsUniqueness.Spatial.NonlinearCoulombMap
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph NonlinearCoulombData
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def constraint (a : Coefficient rank c r) (u : Space rank c r) : MatrixThree rank c r :=
  expansion c hr a (ThirdSobolevAlgebra.exponential c hr (-u)) (ThirdSobolevAlgebra.exponential c hr u)

theorem constraint_analytic (a : Coefficient rank c r) (u : Space rank c r) :
    AnalyticAt ℝ (constraint c hr a) u := by
  have hT : AnalyticAt ℝ (fun v : Space rank c r => ThirdSobolevAlgebra.exponential c hr (-v)) u :=
    (ThirdSobolevAlgebra.exponential_analytic c hr (-u)).comp analyticAt_id.neg
  have hS := ThirdSobolevAlgebra.exponential_analytic c hr u
  exact ((expansion c hr a).analyticAt_bilinear
    (ThirdSobolevAlgebra.exponential c hr (-u),ThirdSobolevAlgebra.exponential c hr u)).comp
      (f := fun v : Space rank c r => (ThirdSobolevAlgebra.exponential c hr (-v),ThirdSobolevAlgebra.exponential c hr v))
      (hT.prod hS)

theorem constraint_ae (a : Coefficient rank c r) (u : Space rank c r) :
    constraint c hr a u =ᵐ[domainMeasure (ball c r)] fun x => ∑ i : Fin 4,
      (gradient (ball c r) (ThirdSobolevAlgebra.exponential c hr (-u)) x i*a x i*
          value (ball c r) (ThirdSobolevAlgebra.exponential c hr u) x +
      value (ball c r) (ThirdSobolevAlgebra.exponential c hr (-u)) x*
          (a x i*gradient (ball c r) (ThirdSobolevAlgebra.exponential c hr u) x i) +
      gradient (ball c r) (ThirdSobolevAlgebra.exponential c hr (-u)) x i*
          gradient (ball c r) (ThirdSobolevAlgebra.exponential c hr u) x i +
      value (ball c r) (ThirdSobolevAlgebra.exponential c hr (-u)) x*
          hessian (ball c r) (ThirdSobolevAlgebra.exponential c hr u) x i i) :=
  expansion_ae c hr a _ _

theorem expansion_unit_unit (a : Coefficient rank c r) :
    expansion c hr a (ThirdSobolevAlgebra.unit c) (ThirdSobolevAlgebra.unit c) = 0 := by
  apply Lp.ext
  filter_upwards [expansion_ae c hr a (ThirdSobolevAlgebra.unit c) (ThirdSobolevAlgebra.unit c),
    Lp.coeFn_zero (E := CoefficientFiber rank) (p := (3 : ℝ≥0∞)) (μ := domainMeasure (ball c r)),
    Lp.coeFn_zero (E := HilbertCurvature.TensorFiber rank) (p := (3 : ℝ≥0∞)) (μ := domainMeasure (ball c r)),
    Lp.coeFn_zero (E := MatrixFiber rank) (p := (3 : ℝ≥0∞)) (μ := domainMeasure (ball c r))]
    with x he hD hH h0
  rw [he,h0]
  simp only [ThirdSobolevAlgebra.unit,ThirdSobolevExt.gradient_constant,ThirdSobolevExt.hessian_constant,hD,hH,
    Pi.zero_apply,PiLp.zero_apply,zero_mul,mul_zero,add_zero,Finset.sum_const_zero]

@[simp] theorem constraint_zero (a : Coefficient rank c r) : constraint c hr a 0 = 0 := by
  simp only [constraint,neg_zero,ThirdSobolevAlgebra.exponential_zero,expansion_unit_unit]

end
end YangMillsUniqueness.Spatial.NonlinearCoulombMap
