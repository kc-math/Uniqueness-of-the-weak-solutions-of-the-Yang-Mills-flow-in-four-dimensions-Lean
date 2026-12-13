import YangMillsUniqueness.Geometry.ClosedMatrixLie
import YangMillsUniqueness.Geometry.MatrixAlgebra
import YangMillsUniqueness.Geometry.OperatorFieldDerivative

/-! Genuine right logarithmic derivatives of smooth group-valued changes.
Lie membership and the infinitesimal adjoint action are conclusions. -/

namespace YangMillsUniqueness.Geometry.MatrixRightLogarithm
noncomputable section
open Set Filter Spatial.WeakCoulombAlignment
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ}

theorem derivative_mul {f g : Domain → MatrixFiber rank} {x : Domain}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : Domain) :
    fderiv ℝ (fun y => f y*g y) x v = fderiv ℝ f x v*g x + f x*fderiv ℝ g x v := by
  let b := (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).isBoundedBilinearMap
  have h := (b.hasFDerivAt (f x,g x)).comp x (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  have he := congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L v) h.fderiv
  change fderiv ℝ (fun y => f y*g y) x v = b.deriv (f x,g x) (fderiv ℝ f x v,fderiv ℝ g x v) at he
  rw [IsBoundedBilinearMap.deriv_apply] at he
  exact he.trans (add_comm _ _)

theorem derivative_transpose {g : Domain → MatrixFiber rank} {x : Domain}
    (hg : DifferentiableAt ℝ g x) (v : Domain) :
    fderiv ℝ (fun y => MatrixFiber.transpose (g y)) x v = MatrixFiber.transpose (fderiv ℝ g x v) := by
  have h := (MatrixFiber.transposeL.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  exact congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L v) h

theorem mem_lie (G : ClosedMatrixGroup rank) {g : Domain → MatrixFiber rank} {x : Domain}
    (hg : DifferentiableAt ℝ g x) (hm : ∀ᶠ y in 𝓝 x, g y ∈ G.carrier) (v : Domain) :
    fderiv ℝ g x v * MatrixFiber.transpose (g x) ∈ G.lie := by
  let l : ℝ → Domain := fun t => x+t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [l, one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf : HasFDerivAt g (fderiv ℝ g x) (l 0) := by simpa only [l,zero_smul,add_zero] using hg.hasFDerivAt
  have hc := hf.comp_hasDerivAt 0 hl
  have hmc : ∀ᶠ t in 𝓝 0, g (l t) ∈ G.carrier := by
    have ht : Tendsto l (𝓝 0) (𝓝 x) := by
      simpa only [l,zero_smul,add_zero] using (show Tendsto l (𝓝 0) (𝓝 (l 0)) from hl.continuousAt)
    exact ht.eventually hm
  have hh := G.logarithmicDerivative_mem_lie hc hmc
  simp only [Function.comp_apply,l,zero_smul,add_zero] at hh
  have hQ : g x ∈ G.carrier := show x ∈ {y | g y ∈ G.carrier} from mem_of_mem_nhds hm
  have hr := G.conjugate_mem hQ hh
  simpa only [ClosedMatrixGroup.conjugate, ← mul_assoc, G.orthogonal _ hQ, one_mul] using hr

theorem orthogonality_derivative (G : ClosedMatrixGroup rank) {g : Domain → MatrixFiber rank} {x : Domain}
    (hg : DifferentiableAt ℝ g x) (hm : ∀ᶠ y in 𝓝 x, g y ∈ G.carrier) (v : Domain) :
    fderiv ℝ g x v * MatrixFiber.transpose (g x) + g x * MatrixFiber.transpose (fderiv ℝ g x v) = 0 := by
  have he : (fun y => g y*MatrixFiber.transpose (g y)) =ᶠ[𝓝 x] fun _ => 1 :=
    hm.mono fun y hy => G.orthogonal _ hy
  have hd := congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L v) (he.fderiv_eq (𝕜 := ℝ))
  have hgt : DifferentiableAt ℝ (fun y => MatrixFiber.transpose (g y)) x := MatrixFiber.transposeL.differentiableAt.comp x hg
  rw [derivative_mul hg hgt v,
    derivative_transpose hg v, fderiv_const_apply, zero_apply] at hd
  exact hd

theorem adjoint_derivative (G : ClosedMatrixGroup rank) {g : Domain → MatrixFiber rank} {x : Domain}
    (hg : DifferentiableAt ℝ g x) (hm : ∀ᶠ y in 𝓝 x, g y ∈ G.carrier) (v : Domain) (u : MatrixFiber rank) :
    fderiv ℝ (fun y => ClosedMatrixGroup.conjugate (g y) u) x v =
      ⁅fderiv ℝ g x v*MatrixFiber.transpose (g x), ClosedMatrixGroup.conjugate (g x) u⁆ := by
  have hQ : g x ∈ G.carrier := show x ∈ {y | g y ∈ G.carrier} from mem_of_mem_nhds hm
  have ho := orthogonality_derivative G hg hm v
  have ht : MatrixFiber.transpose (fderiv ℝ g x v) =
      -(MatrixFiber.transpose (g x)*fderiv ℝ g x v*MatrixFiber.transpose (g x)) := by
    have he := congrArg (fun Z : MatrixFiber rank => MatrixFiber.transpose (g x)*Z) ho
    simp only [mul_add, ← mul_assoc, G.left_inverse hQ, one_mul, mul_zero] at he
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using he
  unfold ClosedMatrixGroup.conjugate
  have hgu : DifferentiableAt ℝ (fun y => g y*u) x := hg.mul_const u
  have hgt : DifferentiableAt ℝ (fun y => MatrixFiber.transpose (g y)) x := MatrixFiber.transposeL.differentiableAt.comp x hg
  rw [derivative_mul hgu hgt v,
    derivative_mul hg (differentiableAt_const (c := u)) v, fderiv_const_apply,
    zero_apply, mul_zero, add_zero, derivative_transpose hg v, ht]
  have hcancel : (fderiv ℝ g x v*MatrixFiber.transpose (g x)) * (g x*u*MatrixFiber.transpose (g x)) =
      fderiv ℝ g x v*u*MatrixFiber.transpose (g x) := by
    simp only [mul_assoc]
    rw [← mul_assoc (MatrixFiber.transpose (g x)) (g x) (u*MatrixFiber.transpose (g x)), G.left_inverse hQ, one_mul]
  rw [Ring.lie_def,hcancel]
  simp only [mul_neg, ← mul_assoc, sub_eq_add_neg]

end
end YangMillsUniqueness.Geometry.MatrixRightLogarithm
