import YangMillsUniqueness.Spatial.SmoothWeakGradient
import YangMillsUniqueness.Geometry.MatrixAlgebra
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Smooth exponential matrix variations

The Frobenius matrix fibre carries its actual real normed algebra
structure. Exponentiating a scalar smooth field times a fixed matrix
gives a smooth matrix field with an explicitly computed spatial gradient.
Membership in a specified matrix group is a separate structural fact.
-/

namespace YangMillsUniqueness.Geometry.MatrixExponential

noncomputable section
open Spatial BallPoincare WeakCoulombAlignment
open scoped ContDiff
variable {rank : ℕ}

def field (V : MatrixFiber rank) (ψ : Domain → ℝ) (t : ℝ) (x : Domain) : MatrixFiber rank :=
  NormedSpace.exp ((t * ψ x) • V)

theorem contDiff_field (V : MatrixFiber rank) {ψ : Domain → ℝ} {n : WithTop ℕ∞}
    (hψ : ContDiff ℝ n ψ) (t : ℝ) : ContDiff ℝ n (field V ψ t) := by
  have ha : AnalyticOnNhd ℝ (NormedSpace.exp : MatrixFiber rank → MatrixFiber rank) Set.univ :=
    fun x _ => NormedSpace.exp_analytic x
  have he : ContDiff ℝ n (NormedSpace.exp : MatrixFiber rank → MatrixFiber rank) := ha.contDiff
  exact he.comp ((show ContDiff ℝ n (fun x => t * ψ x) from contDiff_const.mul hψ).smul contDiff_const)

theorem coordinateGradient_field (V : MatrixFiber rank) {ψ : Domain → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (t : ℝ) (x : Domain) (i : Fin 4) :
    coordinateGradient (field V ψ t) x i =
      (t * WeakCoulombAlignment.testDerivative ψ x i) • (V * field V ψ t x) := by
  have hψx := ((hψ.differentiable (by simp) x).hasFDerivAt).const_smul t
  have hd := (hasDerivAt_exp_smul_const' V (t * ψ x)).hasFDerivAt.comp x hψx
  change HasFDerivAt (field V ψ t) _ x at hd
  rw [SmoothWeakGradient.coordinateGradient_apply, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    WeakCoulombAlignment.testDerivative, field]
  rfl

@[simp] theorem field_zero (V : MatrixFiber rank) (ψ : Domain → ℝ) (x : Domain) :
    field V ψ 0 x = 1 := by simp only [field, zero_mul, zero_smul, NormedSpace.exp_zero]

end
end YangMillsUniqueness.Geometry.MatrixExponential
