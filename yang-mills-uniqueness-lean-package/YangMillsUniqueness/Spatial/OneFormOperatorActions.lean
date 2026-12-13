import YangMillsUniqueness.Geometry.BundleFrameLpTransport
import YangMillsUniqueness.Geometry.HilbertCurvature

/-! Actual finite-dimensional operator actions on one-form derivatives.
The first tensor index labels the one-form component and the second the
direction differentiated, as in the existing weak H1 graph. -/

namespace YangMillsUniqueness.Spatial.OneFormOperatorActions
noncomputable section
open Geometry WeakCoulombAlignment HilbertCurvature
open scoped Topology
variable {rank : ℕ}

private def tensorLinear (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) : TensorFiber rank →ₗ[ℝ] TensorFiber rank where
  toFun D := WithLp.toLp 2 (fun a => WithLp.toLp 2 (fun i => R (D a i)))
  map_add' D E := by ext a i; exact map_add R _ _
  map_smul' c D := by ext a i; exact map_smul R c _
def tensorL (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) : TensorFiber rank →L[ℝ] TensorFiber rank :=
  (tensorLinear R).toContinuousLinearMap

private def lowerLinear (dR : Fin 4 → MatrixFiber rank →L[ℝ] MatrixFiber rank) : CoefficientFiber rank →ₗ[ℝ] TensorFiber rank where
  toFun A := WithLp.toLp 2 (fun a => WithLp.toLp 2 (fun i => dR i (A a)))
  map_add' A B := by ext a i; exact map_add (dR i) _ _
  map_smul' c A := by ext a i; exact map_smul (dR i) c _
def lowerL (dR : Fin 4 → MatrixFiber rank →L[ℝ] MatrixFiber rank) : CoefficientFiber rank →L[ℝ] TensorFiber rank :=
  (lowerLinear dR).toContinuousLinearMap

@[simp] theorem tensorL_apply (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) (D : TensorFiber rank) (a i : Fin 4) :
    tensorL R D a i = R (D a i) := rfl
@[simp] theorem lowerL_apply (dR : Fin 4 → MatrixFiber rank →L[ℝ] MatrixFiber rank) (A : CoefficientFiber rank) (a i : Fin 4) :
    lowerL dR A a i = dR i (A a) := rfl

theorem continuous_tensorL : Continuous (tensorL (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro D
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_id.clm_apply continuous_const))

theorem continuous_lowerL : Continuous (lowerL (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro A
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply i).clm_apply continuous_const))

end
end YangMillsUniqueness.Spatial.OneFormOperatorActions
