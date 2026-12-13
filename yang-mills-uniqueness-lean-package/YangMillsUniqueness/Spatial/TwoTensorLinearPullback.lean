import YangMillsUniqueness.Spatial.C2ChartCoefficients

/-! Exact contravariant composition and inverse recovery for the SAME
actual two-index tensor action used by chart curvature pullback. -/
namespace YangMillsUniqueness.Spatial.TwoTensorLinearPullback
noncomputable section
open Geometry C2ChartCoefficients WeakCoulombAlignment HilbertCurvature
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

def bilinear (F : TensorFiber rank) : Domain →ₗ[ℝ] Domain →ₗ[ℝ] MatrixFiber rank :=
  LinearMap.mk₂ ℝ (fun v w => ∑ a : Fin 4,∑ b : Fin 4,(v a*w b) • F a b)
    (by intro v z w; simp only [PiLp.add_apply,add_mul,add_smul,Finset.sum_add_distrib])
    (by intro s v w; simp only [PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,mul_assoc])
    (by intro v w z; simp only [PiLp.add_apply,mul_add,add_smul,Finset.sum_add_distrib])
    (by
      intro s v w
      simp only [PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_left_comm])

theorem bilinear_apply (F : TensorFiber rank) (v w : Domain) :
    bilinear F v w=∑ a : Fin 4,∑ b : Fin 4,(v a*w b) • F a b := rfl

theorem bilinear_basis (F : TensorFiber rank) (i k : Fin 4) :
    bilinear F (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)=F i k := by
  simp [bilinear_apply,PiLp.single_apply]

def action (L : Domain →L[ℝ] Domain) (F : TensorFiber rank) : TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun k =>
    bilinear F (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single k 1))))

theorem action_apply (L : Domain →L[ℝ] Domain) (F : TensorFiber rank) (i k : Fin 4) :
    action L F i k=bilinear F (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single k 1)) := rfl

theorem action_eq_principal (L : Domain →L[ℝ] Domain) (F : TensorFiber rank) :
    action L F=principal (fun i a => L (EuclideanSpace.single i 1) a) F := rfl

theorem map_eq_sum (L : Domain →L[ℝ] Domain) (v : Domain) :
    L v=∑ a : Fin 4,v a • L (EuclideanSpace.single a 1) := by
  have he := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  conv_lhs => rw [← he,map_sum]
  simp only [map_smul,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]

theorem bilinear_action (L : Domain →L[ℝ] Domain) (F : TensorFiber rank) (v w : Domain) :
    bilinear (action L F) v w=bilinear F (L v) (L w) := by
  calc
    _ = ∑ a : Fin 4,∑ b : Fin 4,(v a*w b) •
        bilinear F (L (EuclideanSpace.single a 1)) (L (EuclideanSpace.single b 1)) := rfl
    _ = bilinear F (∑ a : Fin 4,v a • L (EuclideanSpace.single a 1))
        (∑ b : Fin 4,w b • L (EuclideanSpace.single b 1)) := by
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_smul,Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_comm]
    _ = _ := by rw [← map_eq_sum,← map_eq_sum]

theorem action_comp (L M : Domain →L[ℝ] Domain) (F : TensorFiber rank) :
    action L (action M F)=action (M.comp L) F := by
  ext i k
  change bilinear (action M F) (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single k 1))=_
  rw [bilinear_action]
  rfl

theorem action_id (F : TensorFiber rank) : action (ContinuousLinearMap.id ℝ Domain) F=F := by
  ext i k
  exact bilinear_basis F i k

theorem inverse_recovery (L M : Domain →L[ℝ] Domain) (hLM : L.comp M=ContinuousLinearMap.id ℝ Domain)
    (F : TensorFiber rank) : action M (action L F)=F := by
  rw [action_comp,hLM,action_id]

end
end YangMillsUniqueness.Spatial.TwoTensorLinearPullback
