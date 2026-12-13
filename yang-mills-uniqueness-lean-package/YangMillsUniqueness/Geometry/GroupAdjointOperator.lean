import YangMillsUniqueness.Geometry.PrincipalFrameCocycle
import YangMillsUniqueness.Geometry.MatrixAlgebra
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth actual adjoint operators on the ambient matrix space and on
the genuine closed-group Lie algebra, including disconnected groups. -/

namespace YangMillsUniqueness.Geometry.GroupAdjointOperator
noncomputable section
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ}

def ambient (Q : MatrixFiber rank) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  ((ContinuousLinearMap.mul ℝ (MatrixFiber rank)).flip (MatrixFiber.transpose Q)).comp
    (ContinuousLinearMap.mul ℝ (MatrixFiber rank) Q)

@[simp] theorem ambient_apply (Q X : MatrixFiber rank) : ambient Q X = ClosedMatrixGroup.conjugate Q X := rfl

theorem ambient_smooth : ContDiff ℝ (⊤ : ℕ∞) (ambient (rank := rank)) :=
  (((ContinuousLinearMap.mul ℝ (MatrixFiber rank)).flip.contDiff).comp MatrixFiber.transposeL.contDiff).clm_comp
    (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).contDiff

@[simp] theorem ambient_one : ambient (1 : MatrixFiber rank) = ContinuousLinearMap.id ℝ _ := by
  ext X
  simp only [ambient_apply,ClosedMatrixGroup.conjugate,MatrixFiber.transpose_one,one_mul,mul_one,ContinuousLinearMap.id_apply]

theorem ambient_comp (Q R : MatrixFiber rank) : (ambient R).comp (ambient Q) = ambient (R*Q) := by
  ext X
  simp only [ContinuousLinearMap.comp_apply,ambient_apply,ClosedMatrixGroup.conjugate,MatrixFiber.transpose_mul]
  noncomm_ring

variable (G : ClosedMatrixGroup rank)

def lie (Q : MatrixFiber rank) : G.lie →L[ℝ] G.lie :=
  G.lie.orthogonalProjectionOnto.comp ((ambient Q).comp G.lie.subtypeL)

theorem lie_smooth : ContDiff ℝ (⊤ : ℕ∞) (lie G) :=
  contDiff_const.clm_comp ((ambient_smooth (rank := rank)).clm_comp contDiff_const)

theorem lie_coe {Q : MatrixFiber rank} (hQ : Q ∈ G.carrier) (X : G.lie) :
    (lie G Q X : MatrixFiber rank) = ClosedMatrixGroup.conjugate Q X := by
  change G.lie.starProjection (ClosedMatrixGroup.conjugate Q X) = _
  exact G.lie.starProjection_eq_self_iff.mpr (G.conjugate_mem hQ X.property)

theorem lie_one : lie G (1 : MatrixFiber rank) = ContinuousLinearMap.id ℝ _ := by
  ext X
  simp only [lie_coe G G.one_mem,ClosedMatrixGroup.conjugate,MatrixFiber.transpose_one,one_mul,mul_one,ContinuousLinearMap.id_apply]

theorem lie_comp {Q R : MatrixFiber rank} (hQ : Q ∈ G.carrier) (hR : R ∈ G.carrier) :
    (lie G R).comp (lie G Q) = lie G (R*Q) := by
  ext X
  simp only [ContinuousLinearMap.comp_apply,lie_coe G hR,lie_coe G hQ,lie_coe G (G.mul_mem hR hQ)]
  exact congrArg (fun T : MatrixFiber rank →L[ℝ] MatrixFiber rank => T X) (ambient_comp Q R)

end
end YangMillsUniqueness.Geometry.GroupAdjointOperator
