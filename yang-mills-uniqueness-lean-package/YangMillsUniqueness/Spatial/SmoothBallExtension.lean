import YangMillsUniqueness.Spatial.RadialCollarMaps
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Piecewise

/-!
# A genuine C1 extension across a sphere

The raw extension equals f inside the closed ball and equals
3 f(T1) - 2 f(T2) outside. The two explicit radial reflection maps match
the identity at the sphere, and their derivative combination is exactly
the identity. This proves that the raw extension is globally C1 whenever
f is globally C1. No boundary matching condition is an input to this
concrete extension theorem. Compact support and quantitative norm bounds
are separate steps, supplied by an exterior cutoff and collar estimates.
-/

namespace YangMillsUniqueness.Spatial.SmoothBallExtension

noncomputable section
open Set Metric Filter
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Genuine C1 gluing on a ball. The exterior function needs to be C1
only at exterior and boundary points; it may be singular at the centre. -/
theorem contDiff_piecewise_closedBall (x₀ : E) {r : ℝ}
    {f g : E → F} (hf : ContDiff ℝ 1 f)
    (hg : ∀ x, r ≤ dist x x₀ → ContDiffAt ℝ 1 g x)
    (hvalue : ∀ x, dist x x₀ = r → f x = g x)
    (hderiv : ∀ x, dist x x₀ = r → fderiv ℝ f x = fderiv ℝ g x) :
    ContDiff ℝ 1 ((closedBall x₀ r).piecewise f g) := by
  classical
  let s := closedBall x₀ r
  let H : E → E →L[ℝ] F := s.piecewise (fderiv ℝ f) (fderiv ℝ g)
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨H, ?_, ?_⟩
  · apply continuous_piecewise
    · intro x hx
      exact hderiv x (mem_sphere.mp (frontier_closedBall_subset_sphere hx))
    · exact (hf.continuous_fderiv (by simp)).continuousOn
    · intro x hx
      have hrx : r ≤ dist x x₀ := by
        by_contra h
        have hb : x ∈ interior s := ball_subset_interior_closedBall (lt_of_not_ge h)
        have hc : x ∈ (interior s)ᶜ := (closure_compl (s := s)).subset hx
        exact hc hb
      exact ((hg x hrx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  · intro x
    by_cases hx : x ∈ s
    · change HasFDerivAt (s.piecewise f g) (H x) x
      have hHx : H x = fderiv ℝ f x := by simp [H, hx]
      rw [hHx]
      by_cases hxb : x ∈ ball x₀ r
      · apply (hf.differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq
        filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
        exact piecewise_eq_of_mem s f g (ball_subset_closedBall hy)
      · have he : dist x x₀ = r := le_antisymm hx (not_lt.mp hxb)
        have h₁ : HasFDerivWithinAt (s.piecewise f g) (fderiv ℝ f x) s x :=
          (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt.congr'
            (fun y hy => piecewise_eq_of_mem s f g hy) hx
        have hdg : HasFDerivAt g (fderiv ℝ f x) x := by
          rw [hderiv x he]
          exact ((hg x he.ge).differentiableAt (by simp)).hasFDerivAt
        have h₂ : HasFDerivWithinAt (s.piecewise f g) (fderiv ℝ f x) sᶜ x :=
          hdg.hasFDerivWithinAt.congr
            (fun y hy => piecewise_eq_of_notMem s f g hy)
            ((piecewise_eq_of_mem s f g hx).trans (hvalue x he))
        simpa only [union_compl_self, hasFDerivWithinAt_univ] using h₁.union h₂
    · have hHx : H x = fderiv ℝ g x := by simp [H, hx]
      rw [hHx]
      apply ((hg x (le_of_lt (not_le.mp hx))).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact piecewise_eq_of_notMem s f g hy

open WeakCoulombAlignment RadialCollarMaps

/-- The two-reflection exterior expression. -/
def outer (x₀ : Domain) (r : ℝ) (f : Domain → F) (x : Domain) : F :=
  (3 : ℝ) • f (radialMap x₀ r 1 x) - (2 : ℝ) • f (radialMap x₀ r 2 x)

/-- The actual extension, with the original function on the closed ball. -/
def raw (x₀ : Domain) (r : ℝ) (f : Domain → F) : Domain → F :=
  (closedBall x₀ r).piecewise f (outer x₀ r f)

theorem raw_eq_of_mem (x₀ : Domain) (r : ℝ) (f : Domain → F) {x : Domain}
    (hx : x ∈ closedBall x₀ r) : raw x₀ r f x = f x :=
  piecewise_eq_of_mem _ _ _ hx

theorem raw_eq_of_notMem (x₀ : Domain) (r : ℝ) (f : Domain → F) {x : Domain}
    (hx : x ∉ closedBall x₀ r) : raw x₀ r f x = outer x₀ r f x :=
  piecewise_eq_of_notMem _ _ _ hx

/-- At the sphere the coefficients 3,-2 preserve the original value. -/
theorem outer_eq_of_norm_eq (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    (f : Domain → F) {x : Domain} (hx : ‖x - x₀‖ = r) :
    outer x₀ r f x = f x := by
  rw [outer, radialMap_eq_self_of_norm_eq x₀ hr hx,
    radialMap_eq_self_of_norm_eq x₀ hr hx]
  module

theorem contDiffAt_outer (x₀ : Domain) (r : ℝ) {f : Domain → F}
    (hf : ContDiff ℝ 1 f) {x : Domain} (hx : x ≠ x₀) :
    ContDiffAt ℝ 1 (outer x₀ r f) x :=
  ((hf.contDiffAt.comp x (contDiffAt_radialMap x₀ r 1 hx)).const_smul (3 : ℝ)).sub
    ((hf.contDiffAt.comp x (contDiffAt_radialMap x₀ r 2 hx)).const_smul (2 : ℝ))

/-- Chain rule for the actual exterior expression away from the centre. -/
theorem hasFDerivAt_outer (x₀ : Domain) (r : ℝ) {f : Domain → F}
    (hf : ContDiff ℝ 1 f) {x : Domain} (hx : x ≠ x₀) :
    HasFDerivAt (outer x₀ r f)
      ((3 : ℝ) • (fderiv ℝ f (radialMap x₀ r 1 x)).comp
          (fderiv ℝ (radialMap x₀ r 1) x) -
        (2 : ℝ) • (fderiv ℝ f (radialMap x₀ r 2 x)).comp
          (fderiv ℝ (radialMap x₀ r 2) x)) x := by
  exact (((hf.differentiable (by simp) _).hasFDerivAt.comp x
    ((contDiffAt_radialMap x₀ r 1 hx (n := 1)).differentiableAt (by simp)).hasFDerivAt).const_smul
      (3 : ℝ)).sub
    (((hf.differentiable (by simp) _).hasFDerivAt.comp x
      ((contDiffAt_radialMap x₀ r 2 hx (n := 1)).differentiableAt (by simp)).hasFDerivAt).const_smul
        (2 : ℝ))

/-- The radial derivative identity forces the exterior derivative to
match the original derivative at every boundary point. -/
theorem hasFDerivAt_outer_sphere (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    {f : Domain → F} (hf : ContDiff ℝ 1 f) {x : Domain}
    (hx : ‖x - x₀‖ = r) : HasFDerivAt (outer x₀ r f) (fderiv ℝ f x) x := by
  have hne : x ≠ x₀ := by
    intro he
    simp only [he, sub_self, norm_zero] at hx
    linarith
  apply (hasFDerivAt_outer x₀ r hf hne).congr_fderiv
  rw [radialMap_eq_self_of_norm_eq x₀ hr hx,
    radialMap_eq_self_of_norm_eq x₀ hr hx]
  ext v
  have hc := congrArg (fun L : Domain →L[ℝ] Domain => L v)
    (derivative_combination_sphere x₀ hr hx)
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply] at hc
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply]
  simpa only [map_sub, map_smul] using
    congrArg (fun w : Domain => fderiv ℝ f x w) hc

/-- The explicit extension is genuinely C1 across the sphere and on all
Euclidean space. The global C1 hypothesis is the smooth-test hypothesis
used by the subsequent same-ball Sobolev estimate. -/
theorem contDiff_raw (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    {f : Domain → F} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (raw x₀ r f) := by
  apply contDiff_piecewise_closedBall x₀ hf
  · intro x hx
    apply contDiffAt_outer x₀ r hf
    intro he
    simp only [he, dist_self] at hx
    linarith
  · intro x hx
    exact (outer_eq_of_norm_eq x₀ hr f (by simpa only [dist_eq_norm] using hx)).symm
  · intro x hx
    exact (hasFDerivAt_outer_sphere x₀ hr hf (by simpa only [dist_eq_norm] using hx)).fderiv.symm

end
end YangMillsUniqueness.Spatial.SmoothBallExtension
