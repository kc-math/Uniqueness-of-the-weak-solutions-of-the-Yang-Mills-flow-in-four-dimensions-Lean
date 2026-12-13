import YangMillsUniqueness.Spatial.KernelLpConvolution
import YangMillsUniqueness.Spatial.WeakPoissonCalculus

/-!
# Global L2 derivatives of genuine smooth convolutions

Differentiating a compact C-infinity kernel gives another compact kernel.
The constructed signed-kernel L2 convolution therefore supplies actual
L2 first and second classical derivatives without requiring compact
support or pre-existing derivatives of the original L2 field.
-/

namespace YangMillsUniqueness.Spatial.SobolevConvolutionDerivatives

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakDerivativeConvolution WeakDivergence WeakPoissonCalculus CompactSupportHodge
open scoped ENNReal Topology Convolution ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def TwoJetLp (f : Domain → MatrixFiber rank) : Prop :=
  MemLp f 2 volume ∧ (∀ i : Fin 4, MemLp (coordDeriv f i) 2 volume) ∧
    ∀ i j : Fin 4, MemLp (coordDeriv (coordDeriv f j) i) 2 volume

theorem smooth_memLp {κ : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hsκ : HasCompactSupport κ)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 volume) : MemLp (smooth κ q) 2 volume := by
  have he : smooth κ (hq.toLp q) = smooth κ q := convolution_congr
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip) hq.coeFn_toLp (EventuallyEq.refl (ae volume) κ)
  rw [← he, smooth_eq_convolution]
  exact KernelLpConvolution.pointwise_memLp (hκ.of_le (by simp)) hsκ (hq.toLp q)

theorem coordDeriv_smooth {κ : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hsκ : HasCompactSupport κ)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 volume) (i : Fin 4) :
    coordDeriv (smooth κ q) i = smooth (fun x => testDerivative κ x i) q := by
  funext x
  change fderiv ℝ (smooth κ q) x (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
  rw [EuclideanSpace.basisFun_apply, fderiv_smooth_kernel hκ hsκ (hq.locallyIntegrable (by norm_num))]
  rfl

theorem coordDeriv_smooth_memLp {κ : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hsκ : HasCompactSupport κ)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 volume) (i : Fin 4) :
    MemLp (coordDeriv (smooth κ q) i) 2 volume := by
  rw [coordDeriv_smooth hκ hsκ hq]
  exact smooth_memLp (testDerivative_smooth hκ i) (hsκ.fderiv_apply ℝ (EuclideanSpace.single i 1)) hq

theorem twoJetLp_smooth {κ : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hsκ : HasCompactSupport κ)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 volume) : TwoJetLp (smooth κ q) := by
  refine ⟨smooth_memLp hκ hsκ hq, coordDeriv_smooth_memLp hκ hsκ hq, ?_⟩
  intro i j
  rw [coordDeriv_smooth hκ hsκ hq j]
  exact coordDeriv_smooth_memLp (testDerivative_smooth hκ j)
    (hsκ.fderiv_apply ℝ (EuclideanSpace.single j 1)) hq i

end
end YangMillsUniqueness.Spatial.SobolevConvolutionDerivatives
