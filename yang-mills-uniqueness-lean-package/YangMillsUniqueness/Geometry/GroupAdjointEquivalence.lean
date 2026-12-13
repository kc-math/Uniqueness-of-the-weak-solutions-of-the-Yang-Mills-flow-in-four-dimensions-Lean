import YangMillsUniqueness.Geometry.GroupAdjointOperator
import YangMillsUniqueness.Geometry.ClosedGroupPoints

/-! The actual group-point adjoint representation on the Lie algebra.
Each operator is a continuous linear equivalence, with literal inverse. -/

namespace YangMillsUniqueness.Geometry.GroupAdjointEquivalence
noncomputable section
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

def action (q : G.Point) : G.lie →L[ℝ] G.lie := GroupAdjointOperator.lie G (G.mat q)

@[simp] theorem action_one : action G 1 = ContinuousLinearMap.id ℝ _ := GroupAdjointOperator.lie_one G

theorem action_mul (q r : G.Point) : action G (q*r) = (action G q).comp (action G r) := by
  exact (GroupAdjointOperator.lie_comp G (G.mat_mem r) (G.mat_mem q)).symm

@[simp] theorem action_apply_coe (q : G.Point) (X : G.lie) :
    (action G q X : MatrixFiber rank) = ClosedMatrixGroup.conjugate (G.mat q) X :=
  GroupAdjointOperator.lie_coe G (G.mat_mem q) X

theorem inverse_left (q : G.Point) (X : G.lie) : action G q⁻¹ (action G q X) = X := by
  have he := congrArg (fun T : G.lie →L[ℝ] G.lie => T X) (action_mul G q⁻¹ q)
  simpa only [inv_mul_cancel,action_one,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] using he.symm

theorem inverse_right (q : G.Point) (X : G.lie) : action G q (action G q⁻¹ X) = X := by
  have he := congrArg (fun T : G.lie →L[ℝ] G.lie => T X) (action_mul G q q⁻¹)
  simpa only [mul_inv_cancel,action_one,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] using he.symm

def equiv (q : G.Point) : G.lie ≃L[ℝ] G.lie where
  toLinearEquiv := { (action G q).toLinearMap with
    invFun := action G q⁻¹
    left_inv := inverse_left G q
    right_inv := inverse_right G q }
  continuous_toFun := (action G q).continuous
  continuous_invFun := (action G q⁻¹).continuous

end
end YangMillsUniqueness.Geometry.GroupAdjointEquivalence
