import YangMillsUniqueness.Spatial.KelvinInversionCalculus
import YangMillsUniqueness.Spatial.SmoothBallExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A genuine compact C1 Kelvin extension of smooth Neumann data

A fixed smooth annular cutoff removes the inversion singularity at zero
and gives compact support. It is identically one near the unit sphere.
The actual first-differential matching proves C1 gluing for zero genuine
normal derivative. No weak Laplacian identity or L3 estimate is assumed.
-/

namespace YangMillsUniqueness.Spatial.KelvinBallExtension
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment KelvinInversionCalculus
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

def innerCutoff : ContDiffBump (0 : Domain) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def outerCutoff : ContDiffBump (0 : Domain) where
  rIn := 5/4
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def cutoff (x : Domain) : ℝ := outerCutoff x*(1-innerCutoff x)

theorem cutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) cutoff :=
  outerCutoff.contDiff.mul (contDiff_const.sub innerCutoff.contDiff)

theorem cutoff_nonneg (x : Domain) : 0 ≤ cutoff x :=
  mul_nonneg outerCutoff.nonneg (sub_nonneg.mpr innerCutoff.le_one)

theorem cutoff_le_one (x : Domain) : cutoff x ≤ 1 := by
  have hi := innerCutoff.nonneg' x
  have ho := outerCutoff.le_one (x := x)
  have hio := innerCutoff.le_one (x := x)
  have hop := outerCutoff.nonneg' x
  change outerCutoff x*(1-innerCutoff x) ≤ 1
  nlinarith

theorem cutoff_zero_inner {x : Domain} (hx : ‖x‖ ≤ 1/4) : cutoff x = 0 := by
  have h := innerCutoff.one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right,innerCutoff] using hx)
  rw [cutoff,h,sub_self,mul_zero]

theorem cutoff_zero_outer {x : Domain} (hx : 2 ≤ ‖x‖) : cutoff x = 0 := by
  have h := outerCutoff.zero_of_le_dist (by simpa only [dist_zero_right,outerCutoff] using hx)
  rw [cutoff,h,zero_mul]

theorem cutoff_eq_one_nhds {x : Domain} (hx : ‖x‖ = 1) :
    cutoff =ᶠ[𝓝 x] (1 : Domain → ℝ) := by
  have ho := outerCutoff.eventuallyEq_one_of_mem_ball (show x ∈ ball (0 : Domain) outerCutoff.rIn from by
    simp only [mem_ball,dist_zero_right,outerCutoff,hx]
    norm_num)
  have hp : (1/2 : ℝ) < ‖x‖ := by rw [hx]; norm_num
  have hn := (isOpen_lt continuous_const continuous_norm).mem_nhds hp
  filter_upwards [ho,hn] with y hy hny
  have hi : innerCutoff y = 0 := innerCutoff.zero_of_le_dist (by
    simpa only [dist_zero_right,innerCutoff] using hny.le)
  change outerCutoff y = 1 at hy
  change cutoff y = 1
  rw [cutoff,hy,hi,sub_zero,one_mul]

def exterior (u : Domain → ℝ) (x : Domain) : ℝ := cutoff x*u (inversion x)

theorem exterior_zero_inner (u : Domain → ℝ) {x : Domain} (hx : ‖x‖ ≤ 1/4) : exterior u x = 0 := by
  rw [exterior,cutoff_zero_inner hx,zero_mul]

theorem exterior_zero_outer (u : Domain → ℝ) {x : Domain} (hx : 2 ≤ ‖x‖) : exterior u x = 0 := by
  rw [exterior,cutoff_zero_outer hx,zero_mul]

theorem exterior_contDiff {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (exterior u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    have he : exterior u =ᶠ[𝓝 (0 : Domain)] (0 : Domain → ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (show (0 : Domain) ∈ ball (0 : Domain) (1/4) by simp)] with y hy
      exact exterior_zero_inner u (by simpa only [mem_ball,dist_zero_right] using (mem_ball.mp hy).le)
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact cutoff_contDiff.contDiffAt.mul (hu.contDiffAt.comp x (contDiffAt_inversion hx))

theorem exterior_eq_comp_nhds (u : Domain → ℝ) {x : Domain} (hx : ‖x‖=1) :
    exterior u =ᶠ[𝓝 x] (u ∘ inversion) := by
  filter_upwards [cutoff_eq_one_nhds hx] with y hy
  change cutoff y=1 at hy
  simp only [exterior,hy,one_mul,Function.comp_apply]

theorem exterior_sphere (u : Domain → ℝ) {x : Domain} (hx : ‖x‖=1) : exterior u x=u x :=
  (exterior_eq_comp_nhds u hx).eq_of_nhds.trans (value_match hx)

theorem fderiv_exterior_sphere {u : Domain → ℝ} {x : Domain} (hx : ‖x‖=1)
    (hu : DifferentiableAt ℝ u x) (hν : fderiv ℝ u x x=0) :
    fderiv ℝ (exterior u) x=fderiv ℝ u x := by
  rw [(exterior_eq_comp_nhds u hx).fderiv_eq]
  exact fderiv_match hx hu hν

def extension (u : Domain → ℝ) : Domain → ℝ := (closedBall (0 : Domain) 1).piecewise u (exterior u)

theorem extension_eq_inner (u : Domain → ℝ) {x : Domain} (hx : ‖x‖≤1) : extension u x=u x :=
  piecewise_eq_of_mem _ _ _ (by simpa only [mem_closedBall,dist_zero_right] using hx)

theorem extension_eq_outer (u : Domain → ℝ) {x : Domain} (hx : 1<‖x‖) : extension u x=exterior u x :=
  piecewise_eq_of_notMem _ _ _ (by simpa only [mem_closedBall,dist_zero_right,not_le] using hx)

theorem extension_contDiff_one {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0) : ContDiff ℝ 1 (extension u) := by
  apply SmoothBallExtension.contDiff_piecewise_closedBall (0 : Domain) (hu.of_le (by simp))
  · intro x _
    exact (exterior_contDiff hu).contDiffAt.of_le (by simp)
  · intro x hx
    exact (exterior_sphere u (by simpa only [dist_zero_right] using hx)).symm
  · intro x hx
    have hn : ‖x‖=1 := by simpa only [dist_zero_right] using hx
    exact (fderiv_exterior_sphere hn (hu.differentiable (by simp) x) (hν x hn)).symm

theorem extension_zero_outer (u : Domain → ℝ) {x : Domain} (hx : 2 ≤ ‖x‖) : extension u x=0 := by
  rw [extension_eq_outer u (by linarith),exterior_zero_outer u hx]

theorem extension_hasCompactSupport (u : Domain → ℝ) : HasCompactSupport (extension u) := by
  apply (isCompact_closedBall (0 : Domain) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun hn => hx (extension_zero_outer u hn.le)

end
end YangMillsUniqueness.Spatial.KelvinBallExtension
