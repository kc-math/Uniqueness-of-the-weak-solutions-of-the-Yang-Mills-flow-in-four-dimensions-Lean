import YangMillsUniqueness.Spatial.KelvinBallWeakLaplacian
import YangMillsUniqueness.Spatial.WeakDerivativeConvolution

/-!
# Actual scalar mollification of a weak Laplacian

Compact smooth convolution has its genuine first and second coordinate
derivatives computed on the kernel. Testing the original weak Laplacian
with the actual reflected translated kernel proves the classical
Laplacian identity, with the two reflection signs checked explicitly.
-/

namespace YangMillsUniqueness.Spatial.ScalarWeakLaplacianMollification
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution KelvinBallWeakLaplacian
open scoped Topology ContDiff Convolution BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

def smooth (κ w : Domain → ℝ) : Domain → ℝ :=
  w ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip,volume] κ

theorem smooth_apply (κ w : Domain → ℝ) (x : Domain) :
    smooth κ w x = ∫ y, κ (x-y)*w y := rfl

theorem smooth_eq_convolution (κ w : Domain → ℝ) :
    smooth κ w = κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] w :=
  convolution_flip (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)

theorem contDiff_smooth {κ w : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hs : HasCompactSupport κ) (hw : LocallyIntegrable w volume) :
    ContDiff ℝ (⊤ : ℕ∞) (smooth κ w) :=
  hs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hw hκ

theorem compact_smooth {κ w : Domain → ℝ} (hκ : HasCompactSupport κ)
    (hw : HasCompactSupport w) : HasCompactSupport (smooth κ w) :=
  hw.convolution (ContinuousLinearMap.lsmul ℝ ℝ).flip hκ

theorem derivative_smooth_kernel {κ w : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hs : HasCompactSupport κ) (hw : LocallyIntegrable w volume) (i : Fin 4) :
    derivative (smooth κ w) i = smooth (derivative κ i) w := by
  funext x
  unfold derivative testDerivative smooth
  rw [(hs.hasFDerivAt_convolution_right (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    hw (hκ.of_le (by simp)) x).fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hw (hs.fderiv ℝ) (hκ.continuous_fderiv (by simp)) x
    (EuclideanSpace.single i 1)]

theorem second_smooth_kernel {κ w : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hs : HasCompactSupport κ) (hw : LocallyIntegrable w volume) (i j : Fin 4) :
    derivative (derivative (smooth κ w) i) j = smooth (derivative (derivative κ i) j) w := by
  rw [derivative_smooth_kernel hκ hs hw i]
  exact derivative_smooth_kernel (smooth_derivative hκ i) (compact_derivative hs i) hw j

/-- Outer index `i`, inner index `j`, matching the project's actual Hessian convention. -/
theorem second_smooth_apply {κ w : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hs : HasCompactSupport κ) (hw : LocallyIntegrable w volume) (i j : Fin 4) (x : Domain) :
    derivative (derivative (smooth κ w) j) i x =
      ∫ y : Domain, derivative (derivative κ j) i (x-y)*w y := by
  rw [second_smooth_kernel hκ hs hw j i,smooth_apply]

theorem laplacian_smooth_kernel {κ w : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hs : HasCompactSupport κ) (hw : LocallyIntegrable w volume) (x : Domain) :
    laplacian (smooth κ w) x = smooth (laplacian κ) w x := by
  have hi (i : Fin 4) : Integrable (fun y : Domain => derivative (derivative κ i) i (x-y)*w y) volume :=
    ((compact_derivative (compact_derivative hs i) i).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ).flip hw (smooth_derivative (smooth_derivative hκ i) i).continuous x).integrable
  change (∑ i : Fin 4, derivative (derivative (smooth κ w) i) i x) = _
  simp_rw [second_smooth_kernel hκ hs hw,smooth_apply]
  simp only [laplacian,Finset.sum_mul]
  exact (integral_finsetSum Finset.univ (fun i _ => hi i)).symm

theorem derivative_reflected {κ : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (x : Domain) (i : Fin 4) :
    derivative (fun y => κ (x-y)) i = fun y => -derivative κ i (x-y) := by
  funext y
  exact WeakDerivativeConvolution.testDerivative_reflected hκ x y i

theorem second_reflected {κ : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (x : Domain) (i j : Fin 4) :
    derivative (derivative (fun y => κ (x-y)) i) j =
      fun y => derivative (derivative κ i) j (x-y) := by
  rw [derivative_reflected hκ x i]
  funext y
  unfold derivative testDerivative
  rw [fderiv_fun_neg,neg_apply]
  change -testDerivative (fun z => derivative κ i (x-z)) y j = _
  rw [WeakDerivativeConvolution.testDerivative_reflected (smooth_derivative hκ i),neg_neg]
  rfl

theorem laplacian_reflected {κ : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (x y : Domain) :
    laplacian (fun z => κ (x-z)) y = laplacian κ (x-y) := by
  unfold laplacian
  simp_rw [second_reflected hκ]

/-- The mollified weak equation is the actual classical scalar Laplacian equation. -/
theorem laplacian_smooth {κ w f : Domain → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hs : HasCompactSupport κ) (hw : LocallyIntegrable w volume)
    (hweak : WeakLaplacian w f) (x : Domain) :
    laplacian (smooth κ w) x = smooth κ f x := by
  obtain ⟨ht,hc⟩ := WeakDerivativeConvolution.reflected_kernel_admissible hκ hs x
  have h := hweak (fun y => κ (x-y)) ht hc
  simp_rw [laplacian_reflected hκ] at h
  rw [laplacian_smooth_kernel hκ hs hw,smooth_apply,smooth_apply]
  exact (integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)).trans h

theorem laplacian_normalized_bump {w f : Domain → ℝ} (φ : ContDiffBump (0 : Domain))
    (hw : LocallyIntegrable w volume) (hweak : WeakLaplacian w f) (x : Domain) :
    laplacian (smooth (φ.normed volume) w) x = smooth (φ.normed volume) f x :=
  laplacian_smooth φ.contDiff_normed φ.hasCompactSupport_normed hw hweak x

theorem classical_mollified_equation {κ w f : Domain → ℝ}
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hw : LocallyIntegrable w volume) (hf : LocallyIntegrable f volume)
    (hweak : WeakLaplacian w f) :
    ContDiff ℝ (⊤ : ℕ∞) (smooth κ w) ∧ ContDiff ℝ (⊤ : ℕ∞) (smooth κ f) ∧
      ∀ x, laplacian (smooth κ w) x = smooth κ f x :=
  ⟨contDiff_smooth hκ hs hw,contDiff_smooth hκ hs hf,laplacian_smooth hκ hs hw hweak⟩

end
end YangMillsUniqueness.Spatial.ScalarWeakLaplacianMollification
