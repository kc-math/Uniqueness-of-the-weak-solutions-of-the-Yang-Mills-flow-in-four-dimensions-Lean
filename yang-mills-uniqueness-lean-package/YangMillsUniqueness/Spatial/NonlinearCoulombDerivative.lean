import YangMillsUniqueness.Spatial.NonlinearCoulombMap
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# The actual strict derivative of the nonlinear Coulomb expression

Differentiating the genuine analytic exponential fields gives the
literal operator Delta h + sum_i [a_i,partial_i h] at zero. No elliptic
inverse or weak-divergence identification is assumed in this statement.
-/

namespace YangMillsUniqueness.Spatial.NonlinearCoulombDerivative
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph NonlinearCoulombData NonlinearCoulombMap
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def linearization (a : Coefficient rank c r) : Space rank c r →L[ℝ] MatrixThree rank c r :=
  expansion c hr a (ThirdSobolevAlgebra.unit c) - (expansion c hr a).flip (ThirdSobolevAlgebra.unit c)

theorem strict_derivative_zero (a : Coefficient rank c r) :
    HasStrictFDerivAt (constraint c hr a) (linearization c hr a) 0 := by
  have hS := ThirdSobolevLogarithm.exponential_strict_zero (rank := rank) c hr
  have hT : HasStrictFDerivAt (fun v : Space rank c r => ThirdSobolevAlgebra.exponential c hr (-v))
      (-ContinuousLinearMap.id ℝ (Space rank c r)) 0 := by
    have h := (show HasStrictFDerivAt (ThirdSobolevAlgebra.exponential c hr)
      (ContinuousLinearMap.id ℝ (Space rank c r)) (-((0 : Space rank c r))) from by simpa only [neg_zero] using hS).comp
        (0 : Space rank c r) (hasStrictFDerivAt_id (0 : Space rank c r)).neg
    simpa only [ContinuousLinearMap.id_comp] using h
  have h := (expansion c hr a).hasStrictFDerivAt_of_bilinear hT hS
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    change expansion c hr a (ThirdSobolevAlgebra.unit c) v-expansion c hr a v (ThirdSobolevAlgebra.unit c) =
      expansion c hr a (ThirdSobolevAlgebra.exponential c hr (-0)) v +
        expansion c hr a (-v) (ThirdSobolevAlgebra.exponential c hr 0)
    rw [neg_zero,ThirdSobolevAlgebra.exponential_zero]
    have hn : expansion c hr a (-v) (ThirdSobolevAlgebra.unit c) =
        -expansion c hr a v (ThirdSobolevAlgebra.unit c) := by
      exact congrArg (fun L : Space rank c r →L[ℝ] MatrixThree rank c r => L (ThirdSobolevAlgebra.unit c))
        ((expansion c hr a).map_neg v)
    exact (sub_eq_add_neg _ _).trans (congrArg₂ (· + ·) rfl hn.symm)

theorem linearization_ae (a : Coefficient rank c r) (u : Space rank c r) :
    linearization c hr a u =ᵐ[domainMeasure (ball c r)] fun x => ∑ i : Fin 4,
      (hessian (ball c r) u x i i + ⁅a x i,gradient (ball c r) u x i⁆) := by
  filter_upwards [Lp.coeFn_sub (expansion c hr a (ThirdSobolevAlgebra.unit c) u)
      ((expansion c hr a).flip (ThirdSobolevAlgebra.unit c) u),
    expansion_ae c hr a (ThirdSobolevAlgebra.unit c) u,
    expansion_ae c hr a u (ThirdSobolevAlgebra.unit c),
    ThirdSobolevAlgebra.unit_ae (rank := rank) c (r := r),
    Lp.coeFn_zero (E := CoefficientFiber rank) (p := (3 : ℝ≥0∞)) (μ := domainMeasure (ball c r)),
    Lp.coeFn_zero (E := HilbertCurvature.TensorFiber rank) (p := (3 : ℝ≥0∞)) (μ := domainMeasure (ball c r))]
    with x hsub hL hR hunit hD hH
  change (expansion c hr a (ThirdSobolevAlgebra.unit c) u-
    (expansion c hr a).flip (ThirdSobolevAlgebra.unit c) u) x = _
  rw [hsub]
  change expansion c hr a (ThirdSobolevAlgebra.unit c) u x-
    expansion c hr a u (ThirdSobolevAlgebra.unit c) x = _
  rw [hL,hR]
  simp only [ThirdSobolevAlgebra.unit,ThirdSobolevExt.gradient_constant,
    ThirdSobolevExt.hessian_constant,hD,hH,Pi.zero_apply,PiLp.zero_apply,zero_mul,mul_zero,zero_add,add_zero]
  change value (ball c r) (ThirdSobolevExt.constant (ball c r) 1) x = 1 at hunit
  rw [hunit]
  simp only [one_mul,mul_one]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Ring.lie_def]
  abel

def laplacian : Space rank c r →L[ℝ] MatrixThree rank c r :=
  ∑ i : Fin 4, ThirdSobolevProductData.hessianComponent c i i

theorem laplacian_ae (u : Space rank c r) :
    laplacian c u =ᵐ[domainMeasure (ball c r)] fun x => ∑ i : Fin 4, hessian (ball c r) u x i i := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball c r)) 3 Finset.univ
      (fun i => ThirdSobolevProductData.hessianComponent c i i u),
    ae_all_iff.mpr (fun i => ThirdSobolevProductData.hessianComponent_ae c i i u)] with x hs hi
  change (∑ i : Fin 4, ThirdSobolevProductData.hessianComponent c i i u) x = _
  exact hs.trans (Finset.sum_congr rfl fun i _ => hi i)

theorem linearization_eq (a : Coefficient rank c r) :
    linearization c hr a = laplacian c + ThirdSobolevDrift.drift c hr a := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [linearization_ae c hr a u,laplacian_ae c u,
    ThirdSobolevDrift.drift_ae c hr a u,
    Lp.coeFn_add (laplacian c u) (ThirdSobolevDrift.drift c hr a u)] with x hl hΔ hd hs
  rw [hl]
  change _ = (laplacian c u+ThirdSobolevDrift.drift c hr a u) x
  rw [hs]
  change _ = laplacian c u x+ThirdSobolevDrift.drift c hr a u x
  rw [hΔ,hd]
  exact Finset.sum_add_distrib

end
end YangMillsUniqueness.Spatial.NonlinearCoulombDerivative
