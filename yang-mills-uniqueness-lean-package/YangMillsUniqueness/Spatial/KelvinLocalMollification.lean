import YangMillsUniqueness.Spatial.KelvinBallExtension
import YangMillsUniqueness.Spatial.NewtonCompactHessianIdentity
import YangMillsUniqueness.Spatial.LpMollification

/-!
# Actual interior second-derivative limits of the Kelvin mollifications

Differentiated kernels supported in a sufficiently small ball see only
the original smooth field. Actual compact-test integration by parts
then transfers both derivatives, and the normalized bump approximate
identity proves the pointwise Hessian limit at every interior point.
No boundary W2,3 regularity or derivative-limit hypothesis is supplied.
-/

namespace YangMillsUniqueness.Spatial.KelvinLocalMollification
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution NewtonCompactHessianIdentity
open KelvinBallExtension
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

def kernelSecond (κ w : Domain → ℝ) (i j : Fin 4) (x : Domain) : ℝ :=
  ∫ y : Domain, second κ i j (x-y)*w y

theorem second_support_subset (κ : Domain → ℝ) (i j : Fin 4) :
    tsupport (second κ i j) ⊆ tsupport κ :=
  (WeakPoissonCalculus.testDerivative_support (derivative κ j) i).trans
    (WeakPoissonCalculus.testDerivative_support κ j)

theorem integral_second_transfer {κ u : Domain → ℝ}
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i j : Fin 4) (x : Domain) :
    kernelSecond κ u i j x =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] second u i j) x := by
  have h := integral_second_comm hu (smooth_reflected hκ x) (compact_reflected hs x) j i
  change (∫ y : Domain, second u i j y*reflected x κ y) =
    ∫ y : Domain, u y*second (reflected x κ) j i y at h
  rw [second_reflected hκ x] at h
  have hc : second κ j i=second κ i j := derivative_comm hκ i j
  rw [hc] at h
  have he : kernelSecond κ u i j x = ∫ y : Domain, κ (x-y)*second u i j y := by
    simpa only [kernelSecond,reflected,mul_comm] using h.symm
  rw [he]
  change ((second u i j) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip,volume] κ) x = _
  exact congrFun (convolution_flip (μ := volume) (f := κ) (g := second u i j)
    (ContinuousLinearMap.lsmul ℝ ℝ)) x

theorem localized_kernel_second (u κ : Domain → ℝ) (i j : Fin 4) {ε : ℝ}
    (hs : tsupport κ ⊆ closedBall (0 : Domain) ε) {x : Domain} (hx : ‖x‖+ε<1) :
    kernelSecond κ (extension u) i j x=kernelSecond κ u i j x := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change second κ i j (x-y)*extension u y=second κ i j (x-y)*u y
  by_cases hk : second κ i j (x-y)=0
  · rw [hk,zero_mul,zero_mul]
  · have hm := hs (second_support_subset κ i j (subset_tsupport _ hk))
    have hn : ‖x-y‖≤ε := by simpa only [mem_closedBall,dist_zero_right] using hm
    have hy : ‖y‖≤‖x‖+‖x-y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x (x-y)
    rw [extension_eq_inner u (by linarith)]

theorem normalized_kernel_second_tendsto {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : Domain)} (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i j : Fin 4) {x : Domain} (hx : ‖x‖<1) :
    Tendsto (fun n => kernelSecond ((φ n).normed volume) (extension u) i j x) l
      (𝓝 (second u i j x)) := by
  have hlim := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure Domain))
    hφ (smooth_second hu i j).continuous x
  have hsmall : ∀ᶠ n in l, (φ n).rOut<1-‖x‖ :=
    hφ.eventually (gt_mem_nhds (by linarith : (0 : ℝ)<1-‖x‖))
  apply hlim.congr'
  filter_upwards [hsmall] with n hn
  have hs : tsupport ((φ n).normed volume) ⊆ closedBall (0 : Domain) (φ n).rOut :=
    (φ n).tsupport_normed_eq.subset
  rw [localized_kernel_second u ((φ n).normed volume) i j hs (by linarith)]
  exact (integral_second_transfer ((φ n).contDiff_normed (n := (⊤ : ℕ∞)))
    (φ n).hasCompactSupport_normed hu i j x).symm

end
end YangMillsUniqueness.Spatial.KelvinLocalMollification
