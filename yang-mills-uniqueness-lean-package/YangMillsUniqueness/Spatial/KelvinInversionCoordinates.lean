import YangMillsUniqueness.Spatial.KelvinInversionCalculus
import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionDistribution

/-!
# Coordinate first and second jets of actual Kelvin inversion
-/

namespace YangMillsUniqueness.Spatial.KelvinInversionCoordinates
noncomputable section
open Geometry Set Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel KelvinInversionCalculus
open scoped Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000

def jacobian (k i : Fin 4) (x : Domain) : ℝ :=
  potential x*(if k=i then 1 else 0) - 2*(potential x)^2*x k*x i

def second (k i j : Fin 4) (x : Domain) : ℝ :=
  hessian i j x*x k + first i x*(if k=j then 1 else 0) + first j x*(if k=i then 1 else 0)

theorem jacobian_eq (k i : Fin 4) (x : Domain) :
    jacobian k i x = first i x*x k + potential x*(if k=i then 1 else 0) := by
  unfold jacobian first
  ring

theorem differential_coordinate (k i : Fin 4) (x : Domain) :
    differential x (EuclideanSpace.single i 1) k = jacobian k i x := by
  rw [differential_apply]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
    EuclideanSpace.inner_single_right,one_mul,jacobian,starRingEnd_apply,star_trivial]
  ring

theorem continuousLinearMap_apply (L : Domain →L[ℝ] ℝ) (v : Domain) :
    L v = ∑ k : Fin 4, v k*L (EuclideanSpace.single k 1) := by
  have hv : v = ∑ k : Fin 4, v k • EuclideanSpace.single k 1 := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply]
  nth_rw 1 [hv]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

theorem derivative_comp {u : Domain → ℝ} {x : Domain} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u (inversion x)) (i : Fin 4) :
    testDerivative (u ∘ inversion) x i =
      ∑ k : Fin 4, jacobian k i x*testDerivative u (inversion x) k := by
  have h := hu.hasFDerivAt.comp x (hasFDerivAt_inversion hx)
  rw [testDerivative,h.fderiv,ContinuousLinearMap.comp_apply,continuousLinearMap_apply]
  simp only [differential_coordinate,testDerivative]

theorem differentiableAt_jacobian (k i : Fin 4) {x : Domain} (hx : x ≠ 0) :
    DifferentiableAt ℝ (jacobian k i) x := by
  have he : jacobian k i = (fun y => first i y*coordinate k y + potential y*(if k=i then 1 else 0)) :=
    funext (jacobian_eq k i)
  rw [he]
  exact ((hasFDerivAt_first i hx).differentiableAt.mul (coordinate k).differentiableAt).add
    ((hasFDerivAt_potential hx).differentiableAt.mul_const _)

theorem derivative_jacobian (k i j : Fin 4) {x : Domain} (hx : x ≠ 0) :
    testDerivative (jacobian k i) x j = second k i j x := by
  have h := ((hasFDerivAt_first i hx).mul (coordinate k).hasFDerivAt).add
    ((hasFDerivAt_potential hx).mul_const (if k=i then 1 else 0))
  change HasFDerivAt (fun y => first i y*coordinate k y + potential y*(if k=i then 1 else 0)) _ x at h
  have he : jacobian k i = (fun y => first i y*coordinate k y + potential y*(if k=i then 1 else 0)) :=
    funext (jacobian_eq k i)
  rw [he,testDerivative,h.fderiv]
  change (first i x • coordinate k + x k • firstDerivative i x +
    (if k=i then 1 else 0) • ((-2*(potential x)^2) • innerSL ℝ x)) (EuclideanSpace.single j 1) = _
  have hj := testDerivative_first i j hx
  rw [testDerivative,(hasFDerivAt_first i hx).fderiv] at hj
  simp only [add_apply,smul_apply,coordinate_apply,
    PiLp.single_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,one_mul,smul_eq_mul,
    hj,second,first,starRingEnd_apply,star_trivial]
  ring

theorem trace_second (k : Fin 4) (x : Domain) :
    (∑ i : Fin 4, second k i i x) = -4*(potential x)^2*x k := by
  simp only [second,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,trace_hessian_zero,zero_mul]
  simp only [mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,zero_add]
  unfold first
  ring

theorem jacobian_orthogonal (k l : Fin 4) {x : Domain} (hx : x ≠ 0) :
    (∑ i : Fin 4, jacobian k i x*jacobian l i x) =
      (potential x)^2*(if k=l then 1 else 0) := by
  have hp : (∑ i : Fin 4, (x i)^2)*potential x = 1 := by
    rw [squareNorm_sum,potential]
    exact mul_inv_cancel₀ (squareNorm_pos hx).ne'
  have he (i : Fin 4) : jacobian k i x*jacobian l i x =
      (potential x)^2*(if k=i then if l=i then 1 else 0 else 0) -
      2*(potential x)^3*x k*(if l=i then x i else 0) -
      2*(potential x)^3*x l*(if k=i then x i else 0) +
      4*(potential x)^4*x k*x l*(x i)^2 := by
    unfold jacobian
    split_ifs <;> ring
  have hc : (∑ i : Fin 4, (x i)^2)*(potential x)^4 = (potential x)^3 := by
    calc
      _ = ((∑ i : Fin 4, (x i)^2)*potential x)*(potential x)^3 := by ring
      _ = _ := by rw [hp,one_mul]
  simp_rw [he]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [show (if l=k then 1 else 0 : ℝ) = (if k=l then 1 else 0) by simp only [eq_comm]]
  nlinarith [congrArg (fun t : ℝ => t*x k*x l) hc]

end
end YangMillsUniqueness.Spatial.KelvinInversionCoordinates
