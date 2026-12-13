import YangMillsUniqueness.Spatial.C2ChartWeakCurvature
import YangMillsUniqueness.Spatial.BoundedTestCovariantTensor

/-! Mixed covariant exterior tensors under an actual C2 pullback.
Only the test is differentiated. The Hessian lower term cancels by
symmetry; the connection is an undifferentiated coefficient array. -/

namespace YangMillsUniqueness.Spatial.C2ChartCovariantPolynomial
noncomputable section
open Geometry WeakCoulombAlignment HilbertCurvature C2ChartCoefficients C2ChartWeakCurvature
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

def tensor (D : TensorFiber rank) (A ψ : CoefficientFiber rank) : TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => D j i-D i j+⁅A i,ψ j⁆-⁅A j,ψ i⁆))

theorem mixed_bracket_action (J : Jacobian) (A ψ : CoefficientFiber rank) (i j : Fin 4) :
    ⁅formAction J A i,formAction J ψ j⁆=
      ∑ a : Fin 4, ∑ b : Fin 4, (J i a*J j b) • ⁅A a,ψ b⁆ := by
  change Reuse.realCommutator (∑ a : Fin 4, J i a • A a) (∑ b : Fin 4, J j b • ψ b)=_
  simp only [map_sum,sum_apply,map_smul,smul_apply,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]
  rfl

theorem covariance (J : Jacobian) (H : Hessian) (hH : ∀ i j a, H i j a=H j i a)
    (D : TensorFiber rank) (A ψ : CoefficientFiber rank) :
    tensor (principal J D+lower H ψ) (formAction J A) (formAction J ψ)=
      principal J (tensor D A ψ) := by
  ext i j
  have hL : lower H ψ j i=lower H ψ i j := by simp only [lower_apply,hH j i]
  have hP : principal J D j i=∑ a : Fin 4, ∑ b : Fin 4, (J i a*J j b) • D b a := by
    rw [principal_apply,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm]
  have hB : ⁅formAction J A j,formAction J ψ i⁆=
      ∑ a : Fin 4, ∑ b : Fin 4, (J i a*J j b) • ⁅A b,ψ a⁆ := by
    rw [mixed_bracket_action,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm]
  change (principal J D j i+lower H ψ j i)-(principal J D i j+lower H ψ i j)+
    ⁅formAction J A i,formAction J ψ j⁆-⁅formAction J A j,formAction J ψ i⁆=_
  rw [hL,hP,hB,mixed_bracket_action J A ψ i j]
  simp only [principal_apply,tensor,PiLp.toLp_apply,smul_add,smul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

end
end YangMillsUniqueness.Spatial.C2ChartCovariantPolynomial
