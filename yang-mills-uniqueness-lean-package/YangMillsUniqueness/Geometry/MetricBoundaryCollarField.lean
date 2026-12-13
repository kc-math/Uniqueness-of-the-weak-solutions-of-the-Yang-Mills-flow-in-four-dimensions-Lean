import YangMillsUniqueness.Geometry.MetricRadialTransverse
import YangMillsUniqueness.Geometry.RadialBoundaryCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A concrete annular cutoff and the actual parameterized collar
correction. The Euclidean parameter gives the zero correction; joint
smoothness near that slice and compact spatial support are proved. -/

namespace YangMillsUniqueness.Geometry.MetricBoundaryCollarField
noncomputable section
open Manifold Set Filter Metric Spatial Spatial.WeakCoulombAlignment
open MetricRadialTransverse
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def cutoff (y : Domain) : ℝ :=
  Real.smoothTransition (4*‖y‖^2-1) * Real.smoothTransition (9-4*‖y‖^2)

theorem cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) cutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ) |>.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))))

theorem cutoff_zero_inner {y : Domain} (hy : ‖y‖ ≤ 1/2) : cutoff y = 0 := by
  have hs := mul_self_le_mul_self (norm_nonneg y) hy
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (by nlinarith),zero_mul]

theorem cutoff_zero_outer {y : Domain} (hy : 3/2 ≤ ‖y‖) : cutoff y = 0 := by
  have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3/2) hy
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (show 9-4*‖y‖^2 ≤ 0 by nlinarith),mul_zero]

theorem cutoff_one_sphere {y : Domain} (hy : ‖y‖ = 1) : cutoff y = 1 := by
  rw [cutoff,hy]
  norm_num [Real.smoothTransition.one_of_one_le]

def defining (y : Domain) : ℝ := (‖y‖^2-1)/2

theorem defining_smooth : ContDiff ℝ (⊤ : ℕ∞) defining :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).div_const 2

def correction (B : Coefficients) (z : ℝ × Domain) : Domain :=
  (cutoff z.2*defining z.2) • (jointTransverse B z-z.2)

theorem correction_zero_inner (B : Coefficients) (r : ℝ) {y : Domain} (hy : ‖y‖ ≤ 1/2) :
    correction B (r,y) = 0 := by simp only [correction,cutoff_zero_inner hy,zero_mul,zero_smul]

theorem correction_zero_outer (B : Coefficients) (r : ℝ) {y : Domain} (hy : 3/2 ≤ ‖y‖) :
    correction B (r,y) = 0 := by simp only [correction,cutoff_zero_outer hy,zero_mul,zero_smul]

theorem correction_zero_sphere (B : Coefficients) (r : ℝ) {y : Domain} (hy : ‖y‖ = 1) :
    correction B (r,y) = 0 := by simp only [correction,defining,hy,one_pow,sub_self,zero_div,mul_zero,zero_smul]

theorem correction_zero_parameter (B : Coefficients) (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0)
    (y : Domain) : correction B (0,y) = 0 := by
  simp only [correction,jointTransverse_zero B h0,sub_self,smul_zero]

theorem correction_smooth_at_zero (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) (y : Domain) :
    ContDiffAt ℝ (⊤ : ℕ∞) (correction B) (0,y) := by
  by_cases hy : y=0
  · subst y
    have he : correction B =ᶠ[𝓝 ((0 : ℝ),(0 : Domain))] (fun _ => 0) := by
      filter_upwards [(continuous_snd.norm.tendsto ((0 : ℝ),(0 : Domain))).eventually
        (gt_mem_nhds (by norm_num : ‖(0 : Domain)‖ < (1/2 : ℝ)))] with z hz
      exact correction_zero_inner B z.1 hz.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (((cutoff_smooth.comp contDiff_snd).mul
      (defining_smooth.comp contDiff_snd)).contDiffAt).smul
        ((jointTransverse_smooth_at_zero B hB h0 hy).sub contDiff_snd.contDiffAt)

theorem correction_support (B : Coefficients) (r : ℝ) :
    Function.support (fun y => correction B (r,y)) ⊆ closedBall (0 : Domain) (3/2) := by
  intro y hy
  by_contra hn
  have hn' : 3/2 < ‖y‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hn
  have hh : 3/2 ≤ ‖y‖ := by
    exact hn'.le
  exact hy (correction_zero_outer B r hh)

theorem correction_eventually_zero_outer (B : Coefficients) (r : ℝ) {y : Domain} (hy : 3/2 < ‖y‖) :
    (fun x => correction B (r,x)) =ᶠ[𝓝 y] (fun _ => 0) := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with x hx
  exact correction_zero_outer B r hx.le

theorem fderiv_zero_outer (B : Coefficients) (r : ℝ) {y : Domain} (hy : 3/2 < ‖y‖) :
    fderiv ℝ (fun x => correction B (r,x)) y = 0 := by
  rw [(correction_eventually_zero_outer B r hy).fderiv_eq]
  exact (hasFDerivAt_const (𝕜 := ℝ) (0 : Domain) y).fderiv

theorem fderiv_zero_outside_two (B : Coefficients) (r : ℝ) {y : Domain}
    (hy : y ∉ closedBall (0 : Domain) 2) : fderiv ℝ (fun x => correction B (r,x)) y = 0 := by
  have hnorm : 2 < ‖y‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hy
  exact fderiv_zero_outer B r (by linarith)

def shell : Set Domain := {y | (1/2 : ℝ) ≤ ‖y‖} ∩ closedBall (0 : Domain) (3/2)

theorem shell_compact : IsCompact shell :=
  (isCompact_closedBall (0 : Domain) (3/2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall) inter_subset_right

theorem shell_ne_zero {y : Domain} (hy : y ∈ shell) : y ≠ 0 := by
  intro hz
  have h : (1/2 : ℝ) ≤ ‖y‖ := hy.1
  simp only [hz,norm_zero] at h
  norm_num at h

theorem correction_eventually_zero_inner (B : Coefficients) (r : ℝ) {y : Domain} (hy : ‖y‖ < 1/2) :
    (fun x => correction B (r,x)) =ᶠ[𝓝 y] (fun _ => 0) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy)] with x hx
  exact correction_zero_inner B r hx.le

theorem correction_smooth_of_shell (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (r : ℝ) (hd : ∀ y ∈ shell, denominator (scaled B r) y ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => correction B (r,y)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hi : ‖y‖ < 1/2
  · exact contDiffAt_const.congr_of_eventuallyEq (correction_eventually_zero_inner B r hi)
  · by_cases ho : 3/2 < ‖y‖
    · exact contDiffAt_const.congr_of_eventuallyEq (correction_eventually_zero_outer B r ho)
    · have hy : y ∈ shell := ⟨le_of_not_gt hi,by
        simpa only [mem_closedBall,dist_zero_right] using le_of_not_gt ho⟩
      have hs : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (scaled B r i j) y := by
        intro i j
        change ContDiffAt ℝ (⊤ : ℕ∞) (fun x => B i j (r • x)) y
        simpa only [Function.comp_def, id_eq] using
          ((hB i j).comp (contDiff_id.const_smul r)).contDiffAt
      exact ((cutoff_smooth.mul defining_smooth).contDiffAt).smul
        ((transverse_smooth_at (scaled B r) hs (hd y hy)).sub contDiffAt_id)

theorem eventually_correction_smooth (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ContDiff ℝ (⊤ : ℕ∞) (fun y => correction B (r,y)) := by
  obtain ⟨R,hR,V,_hV,hKV,hpos⟩ := exists_positive_tube B hB h0 shell_compact (fun _y hy => shell_ne_zero hy)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with r hr
  apply correction_smooth_of_shell B hB r
  intro y hy
  exact (hpos r hr y (hKV hy)).ne'

def velocity (B : Coefficients) (r : ℝ) (y : Domain) : Domain :=
  cutoff y • (transverse (scaled B r) y-y)

theorem correction_eq_radial (B : Coefficients) (r : ℝ) (y : Domain) :
    correction B (r,y) = RadialBoundaryCollar.correction (velocity B r) y := by
  change (cutoff y*defining y) • (transverse (scaled B r) y-y) =
    RadialBoundaryCollar.defining y • (cutoff y • (transverse (scaled B r) y-y))
  rw [smul_smul,mul_comm]
  rfl

theorem velocity_differentiable_at (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (r : ℝ) {y : Domain} (hd : denominator (scaled B r) y ≠ 0) :
    DifferentiableAt ℝ (velocity B r) y := by
  apply ContDiffAt.differentiableAt (n := (⊤ : ℕ∞)) _ (by norm_num)
  exact cutoff_smooth.contDiffAt.smul
    ((transverse_smooth_at (scaled B r)
      (fun i j => by
        change ContDiffAt ℝ (⊤ : ℕ∞) (fun x => B i j (r • x)) y
        simpa only [Function.comp_def, id_eq] using
          ((hB i j).comp (contDiff_id.const_smul r)).contDiffAt) hd).sub contDiffAt_id)

theorem fderiv_map_sphere (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (r : ℝ) {y : Domain} (hy : ‖y‖=1) (hd : denominator (scaled B r) y ≠ 0) :
    fderiv ℝ (fun x => x+correction B (r,x)) y =
      RadialBoundaryCollar.boundaryDerivative (transverse (scaled B r) y-y) y := by
  have he : (fun x => x+correction B (r,x)) = RadialBoundaryCollar.map (velocity B r) := by
    funext x
    rw [correction_eq_radial]
    rfl
  rw [he,RadialBoundaryCollar.fderiv_map_boundary (velocity_differentiable_at B hB r hd) hy]
  simp only [velocity,cutoff_one_sphere hy,one_smul]

end
end YangMillsUniqueness.Geometry.MetricBoundaryCollarField
