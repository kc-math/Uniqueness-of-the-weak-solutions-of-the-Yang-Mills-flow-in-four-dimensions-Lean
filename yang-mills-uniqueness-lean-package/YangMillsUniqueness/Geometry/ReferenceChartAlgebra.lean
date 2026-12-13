import YangMillsUniqueness.Spatial.OneFormOperatorActions
import YangMillsUniqueness.Spatial.C2ChartCoefficients

/-! Finite coefficient algebra for the target-reference term under a
spatial chart. The derivative law retains the actual Hessian lower term. -/

namespace YangMillsUniqueness.Geometry.ReferenceChartAlgebra
noncomputable section
open Spatial Spatial.WeakCoulombAlignment HilbertCurvature
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {rank : ℕ} (L : Domain →L[ℝ] Domain)
  (B C : Fin 4 → MatrixFiber rank →L[ℝ] MatrixFiber rank)

theorem lower_transport (hB : ∀ i, C i = ∑ j : Fin 4, (L (EuclideanSpace.single i 1)) j • B j)
    (A : CoefficientFiber rank) :
    OneFormOperatorActions.lowerL C (NonlinearChartDifferential.action L A) =
      C2ChartCoefficients.principal (fun i j => (L (EuclideanSpace.single i 1)) j)
        (OneFormOperatorActions.lowerL B A) := by
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro i
  change C i (NonlinearChartDifferential.action L A a) = _
  rw [NonlinearChartDifferential.action_apply, map_sum]
  simp only [map_smul]
  simp only [hB i, sum_apply, smul_apply,
    Finset.smul_sum, smul_smul, C2ChartCoefficients.principal_apply, OneFormOperatorActions.lowerL_apply]

theorem derivative_transport (hB : ∀ i, C i = ∑ j : Fin 4, (L (EuclideanSpace.single i 1)) j • B j)
    (H : C2ChartCoefficients.Hessian) (A : CoefficientFiber rank) (D : TensorFiber rank) :
    C2ChartCoefficients.principal (fun i j => (L (EuclideanSpace.single i 1)) j) D +
        C2ChartCoefficients.lower H A + OneFormOperatorActions.lowerL C (NonlinearChartDifferential.action L A) =
      C2ChartCoefficients.principal (fun i j => (L (EuclideanSpace.single i 1)) j)
        (D + OneFormOperatorActions.lowerL B A) + C2ChartCoefficients.lower H A := by
  have hp : C2ChartCoefficients.principal (fun i j => (L (EuclideanSpace.single i 1)) j)
      (D + OneFormOperatorActions.lowerL B A) =
      C2ChartCoefficients.principal (fun i j => (L (EuclideanSpace.single i 1)) j) D +
      C2ChartCoefficients.principal (fun i j => (L (EuclideanSpace.single i 1)) j) (OneFormOperatorActions.lowerL B A) :=
    map_add (C2ChartCoefficients.principalL _) _ _
  rw [lower_transport L B C hB A, hp]
  abel

end
end YangMillsUniqueness.Geometry.ReferenceChartAlgebra
