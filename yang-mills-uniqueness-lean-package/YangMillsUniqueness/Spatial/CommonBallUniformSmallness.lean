import YangMillsUniqueness.Spatial.InteriorBallUniformSmallness
import YangMillsUniqueness.Spatial.OpenBallRestrictionFunctor

/-! One actual interior ball makes two continuous compact-time L2
paths uniformly small. The smaller selected ball retains the first
path's bound by actual restriction contraction; no cancellation-prone
sum of the two curvature fields is used. -/

namespace YangMillsUniqueness.Spatial.CommonBallUniformSmallness
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set Domain}

theorem exists_ball (hU : IsOpen U) {b : Domain} (hb : b∈U) {T : ℝ}
    (F : ℝ → Lp V 2 (domainMeasure U)) (hF : ContinuousOn F (Icc 0 T))
    (H : ℝ → Lp W 2 (domainMeasure U)) (hH : ContinuousOn H (Icc 0 T))
    {ε δ R : ℝ} (hε : 0<ε) (hδ : 0<δ) (hR : 0<R) :
    ∃ (r : ℝ) (_hr : 0<r) (hBU : ball b r⊆U), r<R ∧
      (∀ t∈Icc (0 : ℝ) T, ‖OpenBallRestriction.map hBU 2 (F t)‖<ε) ∧
      ∀ t∈Icc (0 : ℝ) T, ‖OpenBallRestriction.map hBU 2 (H t)‖<δ := by
  obtain ⟨a,ha,hBa,_haR,hsmallF⟩ := InteriorBallUniformSmallness.exists_ball hU hb F hF hε hR
  obtain ⟨s,hs,hBs,hsR,hsmallH⟩ := InteriorBallUniformSmallness.exists_ball hU hb H hH hδ
    (div_pos (lt_min ha hR) (by norm_num) : 0<min a R/2)
  have hr : 0<2*s := mul_pos (by norm_num) hs
  have hsmin : 2*s<min a R := by linarith
  have hsub : ball b (2*s)⊆ball b (2*a) := ball_subset_ball (by
    have hsa := hsmin.trans_le (min_le_left _ _)
    linarith)
  refine ⟨2*s,hr,hBs,hsmin.trans_le (min_le_right _ _),?_,hsmallH⟩
  intro t ht
  exact (OpenBallRestrictionFunctor.norm_mono hBa hsub 2 (F t)).trans_lt (hsmallF t ht)

end
end YangMillsUniqueness.Spatial.CommonBallUniformSmallness
