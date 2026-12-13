import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Directional product rules for actual bounded-operator fields. -/

namespace YangMillsUniqueness.Geometry.OperatorFieldDerivative
noncomputable section
variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem apply {F : X → V →L[ℝ] W} {q : X → V} {x : X}
    (hF : DifferentiableAt ℝ F x) (hq : DifferentiableAt ℝ q x) (v : X) :
    fderiv ℝ (fun y => F y (q y)) x v =
      fderiv ℝ F x v (q x) + F x (fderiv ℝ q x v) := by
  have h := hF.hasFDerivAt.clm_apply hq.hasFDerivAt
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_comm] using congrArg (fun L => L v) h.fderiv

theorem apply_const {F : X → V →L[ℝ] W} {x : X}
    (hF : DifferentiableAt ℝ F x) (u : V) (v : X) :
    fderiv ℝ (fun y => F y u) x v = fderiv ℝ F x v u := by
  simpa using
    apply hF (differentiableAt_const (c := u)) v

end
end YangMillsUniqueness.Geometry.OperatorFieldDerivative
