import YangMillsUniqueness.Spatial.ScalarWeakLaplacianMollification
import YangMillsUniqueness.Spatial.ScalarMollifierThree
import YangMillsUniqueness.Spatial.NewtonCompactHessianThree

/-!
# Uniform cubic Hessian bounds for actual weak-Laplacian mollifications

The constructed classical mollified equation, actual normalized L3
contraction and proved whole-space compact-smooth Hessian estimate give
uniform estimates independent of the chosen normalized smooth bump.
-/

namespace YangMillsUniqueness.Spatial.ScalarWeakLaplacianHessianThree
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution NewtonCompactHessianIdentity
open KelvinBallWeakLaplacian ScalarWeakLaplacianMollification
open scoped ENNReal Topology Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

theorem laplacian_eLpNorm_le (φ : ContDiffBump (0 : Domain))
    {w f : Domain → ℝ} (hw : LocallyIntegrable w volume) (hweak : WeakLaplacian w f)
    (hf : MemLp f 3 (volume : Measure Domain)) :
    eLpNorm (laplacian (smooth (φ.normed volume) w)) 3 volume ≤ eLpNorm f 3 volume := by
  have he : laplacian (smooth (φ.normed volume) w) = smooth (φ.normed volume) f :=
    funext (laplacian_normalized_bump φ hw hweak)
  rw [he,smooth_eq_convolution]
  exact ScalarMollifierThree.convolution_eLpNorm_le φ hf

theorem coefficient_eLpNorm_le (φ : ContDiffBump (0 : Domain))
    {w f : Domain → ℝ} (hw : LocallyIntegrable w volume) (hsw : HasCompactSupport w)
    (hweak : WeakLaplacian w f) (hf : MemLp f 3 (volume : Measure Domain)) (i j : Fin 4) :
    eLpNorm (second (smooth (φ.normed volume) w) i j) 3 volume ≤
      ENNReal.ofReal NewtonCompactHessianThree.coefficientConstant*eLpNorm f 3 volume := by
  have hb := NewtonCompactHessianThree.coefficient_eLpNorm_le (smooth (φ.normed volume) w)
    (contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed hw)
    (compact_smooth φ.hasCompactSupport_normed hsw) i j
  exact hb.trans (mul_le_mul_right (laplacian_eLpNorm_le φ hw hweak hf) _)

theorem hessian_eLpNorm_le (φ : ContDiffBump (0 : Domain))
    {w f : Domain → ℝ} (hw : LocallyIntegrable w volume) (hsw : HasCompactSupport w)
    (hweak : WeakLaplacian w f) (hf : MemLp f 3 (volume : Measure Domain)) :
    eLpNorm (NewtonCompactHessianThree.hessian (smooth (φ.normed volume) w)) 3 volume ≤
      ENNReal.ofReal NewtonCompactHessianThree.constant*eLpNorm f 3 volume := by
  have hb := NewtonCompactHessianThree.hessian_eLpNorm_le (smooth (φ.normed volume) w)
    (contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed hw)
    (compact_smooth φ.hasCompactSupport_normed hsw)
  exact hb.trans (mul_le_mul_right (laplacian_eLpNorm_le φ hw hweak hf) _)

end
end YangMillsUniqueness.Spatial.ScalarWeakLaplacianHessianThree
