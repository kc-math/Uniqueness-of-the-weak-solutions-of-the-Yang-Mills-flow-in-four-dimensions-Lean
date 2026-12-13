import YangMillsUniqueness.Spatial.KelvinBallExtension
import YangMillsUniqueness.Spatial.ScalarNeumannGluing

/-!
# The genuine weak Laplacian of the compact Kelvin extension

The C1 extension has its classical derivatives on either open side of
the sphere. The sphere is null, and the independently proved interior
and exterior Neumann Green identities identify the same piecewise
classical Laplacian distributionally. No weak gluing or boundary elliptic
estimate is an assumption.
-/

namespace YangMillsUniqueness.Spatial.KelvinBallWeakLaplacian
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution ScalarNeumannGluing
open KelvinBallExtension
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

def WeakLaplacian (u f : Domain → ℝ) : Prop :=
  ∀ φ : Domain → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x : Domain, u x*laplacian φ x) = ∫ x : Domain, φ x*f x

theorem continuous_derivative_one {u : Domain → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin 4) :
    Continuous (derivative u i) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

theorem integral_parts_one {u φ : Domain → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) (i : Fin 4) :
    (∫ x : Domain, u x*derivative φ i x) = -(∫ x : Domain, derivative u i x*φ x) := by
  have hi1 : Integrable (fun x => derivative u i x*φ x) volume :=
    ((continuous_derivative_one hu i).mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hi2 : Integrable (fun x => u x*derivative φ i x) volume :=
    (hu.continuous.mul (smooth_derivative hφ i).continuous).integrable_of_hasCompactSupport
      (compact_derivative hs i).mul_left
  have hi0 : Integrable (fun x => u x*φ x) volume :=
    (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) hi1 hi2 hi0
    (fun x _ => hu.differentiable (by norm_num) x) (fun x _ => hφ.differentiable (by simp) x)

theorem integral_laplacian_test_one {u φ : Domain → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) :
    (∫ x : Domain, u x*laplacian φ x) = -(∫ x : Domain, pairing u φ x) := by
  have hi (i : Fin 4) : Integrable (fun x => u x*derivative (derivative φ i) i x) volume :=
    (hu.continuous.mul (smooth_derivative (smooth_derivative hφ i) i).continuous).integrable_of_hasCompactSupport
      (compact_derivative (compact_derivative hs i) i).mul_left
  have hj (i : Fin 4) : Integrable (fun x => derivative φ i x*derivative u i x) volume :=
    ((smooth_derivative hφ i).continuous.mul (continuous_derivative_one hu i)).integrable_of_hasCompactSupport
      (compact_derivative hs i).mul_right
  have he (i : Fin 4) : (∫ x : Domain, u x*derivative (derivative φ i) i x) =
      -(∫ x : Domain, derivative φ i x*derivative u i x) := by
    simpa only [mul_comm] using integral_parts_one hu (smooth_derivative hφ i) (compact_derivative hs i) i
  simp only [pairing,laplacian,Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i),
    integral_finsetSum Finset.univ (fun i _ => hj i)]
  simp only [he,Finset.sum_neg_distrib]

theorem fderiv_extension_inner (u : Domain → ℝ) {x : Domain} (hx : ‖x‖<1) :
    fderiv ℝ (extension u) x=fderiv ℝ u x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : Domain) 1 by simpa only [mem_ball,dist_zero_right] using hx)] with y hy
  exact extension_eq_inner u (by simpa only [dist_zero_right] using (mem_ball.mp hy).le)

theorem fderiv_extension_outer (u : Domain → ℝ) {x : Domain} (hx : 1<‖x‖) :
    fderiv ℝ (extension u) x=fderiv ℝ (exterior u) x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hnbhd := (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  filter_upwards [hnbhd] with y hy
  exact extension_eq_outer u hy

theorem pairing_extension_ae (u φ : Domain → ℝ) :
    pairing (extension u) φ =ᵐ[(volume : Measure Domain)] gluedPairing 1 u (exterior u) φ := by
  have hn : ∀ᵐ x ∂(volume : Measure Domain), x ∉ sphere (0 : Domain) 1 :=
    compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume 0 1)
  filter_upwards [hn] with x hx
  by_cases hi : ‖x‖<1
  · have hm : x ∈ ball (0 : Domain) 1 := by simpa only [mem_ball,dist_zero_right] using hi
    rw [gluedPairing,piecewise_eq_of_mem _ _ _ hm]
    simp only [pairing,derivative,testDerivative,fderiv_extension_inner u hi]
  · have hs : ‖x‖≠1 := by simpa only [mem_sphere,dist_zero_right] using hx
    have ho : 1<‖x‖ := lt_of_le_of_ne (not_lt.mp hi) hs.symm
    have hm : x ∉ ball (0 : Domain) 1 := by simpa only [mem_ball,dist_zero_right] using hi
    rw [gluedPairing,piecewise_eq_of_notMem _ _ _ hm]
    simp only [pairing,derivative,testDerivative,fderiv_extension_outer u ho]

def source (u : Domain → ℝ) : Domain → ℝ := gluedSource 1 u (exterior u)

theorem weak_laplacian {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0) : WeakLaplacian (extension u) (source u) := by
  have hv := exterior_contDiff hu
  have hνu : NormalZero 1 u := normalZero_of_radial u hν
  have hνv : NormalZero 1 (exterior u) := by
    apply normalZero_of_radial
    intro x hx
    rw [fderiv_exterior_sphere hx (hu.differentiable (by simp) x) (hν x hx)]
    exact hν x hx
  intro φ hφ hs
  have h := integral_laplacian_test_one (extension_contDiff_one hu hν) hφ hs
  rw [integral_congr_ae (pairing_extension_ae u φ),
    integral_glued (by norm_num : 0<(1:ℝ)) hu hv hφ hs hνu hνv,neg_neg] at h
  exact h

end
end YangMillsUniqueness.Spatial.KelvinBallWeakLaplacian
