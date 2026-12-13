import YangMillsUniqueness.Spatial.NewtonRegularizedL2Kernel
import YangMillsUniqueness.Spatial.KernelLpConvolution
import YangMillsUniqueness.Spatial.WeakPoissonCalculus

/-!
# Actual regularized Newton potentials with L2 first derivatives

A compact smooth scalar forcing smooths the globally smooth regularized
potential. Genuine weak convolution calculus identifies both derivative
levels. The first derivative kernels really belong to L2, so the same
potential has a constructed L2 gradient, without an L2 value premise.
-/

namespace YangMillsUniqueness.Spatial.NewtonRegularizedL2Jets
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare
open NewtonFundamentalSolutionRegularization NewtonRegularizedL2Kernel
open WeakDerivativeConvolution
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {ε : ℝ}

def lift (M : MatrixFiber rank) : ℝ →L[ℝ] MatrixFiber rank := (ContinuousLinearMap.id ℝ ℝ).smulRight M
@[simp] theorem lift_apply (M : MatrixFiber rank) (t : ℝ) : lift M t = t • M := rfl

def kernel (ε : ℝ) (M : MatrixFiber rank) (x : Domain) : MatrixFiber rank := regularized ε x • M
def firstKernel (ε : ℝ) (M : MatrixFiber rank) (i : Fin 4) (x : Domain) : MatrixFiber rank :=
  NewtonFundamentalSolutionRegularization.first ε i x • M
def hessianKernel (ε : ℝ) (M : MatrixFiber rank) (i j : Fin 4) (x : Domain) : MatrixFiber rank :=
  NewtonFundamentalSolutionRegularization.hessian ε i j x • M
def sourceKernel (ε : ℝ) (M : MatrixFiber rank) (x : Domain) : MatrixFiber rank := source ε x • M

theorem smooth_kernel (hε : 0 < ε) (M : MatrixFiber rank) : ContDiff ℝ (⊤ : ℕ∞) (kernel ε M) :=
  (contDiff_regularized hε).smul contDiff_const

theorem kernel_gradient (hε : 0 < ε) (M : MatrixFiber rank) (x : Domain) (i : Fin 4) :
    coordinateGradient (kernel ε M) x i = firstKernel ε M i x := by
  rw [SmoothWeakGradient.coordinateGradient_apply]
  have hd := (hasFDerivAt_regularized hε x).smul_const M
  change (fderiv ℝ (fun y => regularized ε y • M) x) _ = _
  rw [hd.fderiv]
  change ((-2*(regularized ε x)^2) • innerSL ℝ x) (EuclideanSpace.single i 1) • M = _
  simp only [smul_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    one_mul,smul_eq_mul,firstKernel,NewtonFundamentalSolutionRegularization.first,
    starRingEnd_apply,star_trivial]
  congr 1
  ring

theorem smooth_firstKernel (hε : 0 < ε) (M : MatrixFiber rank) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (firstKernel ε M i) := by
  have he : firstKernel ε M i = fun x => coordinateGradient (kernel ε M) x i :=
    (funext fun x => kernel_gradient hε M x i).symm
  rw [he]
  exact ((smooth_kernel hε M).fderiv_right (by simp)).clm_apply contDiff_const

theorem firstKernel_gradient (hε : 0 < ε) (M : MatrixFiber rank) (x : Domain) (i j : Fin 4) :
    coordinateGradient (firstKernel ε M i) x j = hessianKernel ε M i j x := by
  rw [SmoothWeakGradient.coordinateGradient_apply]
  have hd := (hasFDerivAt_first hε i x).smul_const M
  change (fderiv ℝ (fun y => NewtonFundamentalSolutionRegularization.first ε i y • M) x) _ = _
  rw [hd.fderiv]
  change firstDerivative ε i x (EuclideanSpace.single j 1) • M = _
  have he := testDerivative_first hε i j x
  rw [testDerivative,(hasFDerivAt_first hε i x).fderiv] at he
  exact congrArg (fun t : ℝ => t • M) he

theorem firstKernel_memLp (hε : 0 < ε) (M : MatrixFiber rank) (i : Fin 4) :
    MemLp (firstKernel ε M i) 2 (volume : Measure Domain) :=
  (lift M).comp_memLp' (first_memLp_two hε i)

def potential (ε : ℝ) (f : Domain → ℝ) (M : MatrixFiber rank) : Domain → MatrixFiber rank :=
  smooth f (kernel ε M)

theorem smooth_potential (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) :
    ContDiff ℝ (⊤ : ℕ∞) (potential ε f M) :=
  contDiff_smooth hf hs (smooth_kernel hε M).continuous.locallyIntegrable

theorem potential_gradient (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) (x : Domain) (i : Fin 4) :
    coordinateGradient (potential ε f M) x i = smooth f (firstKernel ε M i) x := by
  rw [SmoothWeakGradient.coordinateGradient_apply]
  change fderiv ℝ (smooth f (kernel ε M)) x (EuclideanSpace.single i 1) = _
  rw [fderiv_smooth_coordinate hf hs (smooth_kernel hε M).continuous.locallyIntegrable
    (SmoothWeakGradient.weakGradient_coordinateGradient ((smooth_kernel hε M).of_le (by simp)) univ)]
  simp_rw [kernel_gradient hε M]
  rfl

theorem potential_second (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) (x : Domain) (i j : Fin 4) :
    coordinateGradient (fun y => coordinateGradient (potential ε f M) y i) x j =
      smooth f (hessianKernel ε M i j) x := by
  have he : (fun y => coordinateGradient (potential ε f M) y i) = smooth f (firstKernel ε M i) :=
    funext fun y => potential_gradient hε f hf hs M y i
  rw [he,SmoothWeakGradient.coordinateGradient_apply]
  rw [fderiv_smooth_coordinate hf hs (smooth_firstKernel hε M i).continuous.locallyIntegrable
    (SmoothWeakGradient.weakGradient_coordinateGradient ((smooth_firstKernel hε M i).of_le (by simp)) univ)]
  simp_rw [firstKernel_gradient hε M]
  rfl

theorem potential_gradient_memLp (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (M : MatrixFiber rank) :
    MemLp (coordinateGradient (potential ε f M)) 2 (volume : Measure Domain) := by
  apply MemLp.of_eval_piLp
  intro i
  let q := (firstKernel_memLp hε M i).toLp (firstKernel ε M i)
  have hm := KernelLpConvolution.pointwise_memLp (hf.of_le (by simp)) hs q
  apply hm.ae_eq
  rw [← smooth_eq_convolution f q]
  have he : smooth f q = smooth f (firstKernel ε M i) := by
    unfold smooth
    apply convolution_congr ((ContinuousLinearMap.lsmul ℝ ℝ).flip)
    · exact (firstKernel_memLp hε M i).coeFn_toLp
    · exact EventuallyEq.refl _ _
  rw [he]
  exact Eventually.of_forall fun x => (potential_gradient hε f hf hs M x i).symm

end
end YangMillsUniqueness.Spatial.NewtonRegularizedL2Jets
