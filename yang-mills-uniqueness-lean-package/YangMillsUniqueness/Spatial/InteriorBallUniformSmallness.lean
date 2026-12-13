import YangMillsUniqueness.Spatial.OpenBallRestriction
import YangMillsUniqueness.Analysis.UniformLocalCurvaturePaths

/-! A genuine continuous compact-time L2 path admits an interior ball
with uniformly small actual restricted L2 norm, at every prescribed
interior point and below any positive radius cap. The radius and
smallness are constructed from uniform absolute continuity. -/

namespace YangMillsUniqueness.Spatial.InteriorBallUniformSmallness
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set Domain}

theorem exists_ball (hU : IsOpen U) {b : Domain} (hb : b ∈ U) {T : ℝ}
    (F : ℝ → Lp V 2 (domainMeasure U)) (hF : ContinuousOn F (Icc 0 T))
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ (r : ℝ) (_hr : 0 < r) (hBU : ball b (2*r) ⊆ U), r < R ∧
      ∀ t ∈ Icc 0 T, ‖OpenBallRestriction.map hBU 2 (F t)‖ < ε := by
  obtain ⟨δ,hδ,hbound⟩ := UniformLocalCurvature.continuousOn_uniform_absolute_continuity isCompact_Icc hF hε
  obtain ⟨a,ha,hμa⟩ := UniformLocalCurvature.exists_small_measure_ball (μ := (volume : Measure Domain)) b
    (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨d,hd,hBd⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hb)
  let r := min d (min a R)/4
  have hmin : 0 < min d (min a R) := lt_min hd (lt_min ha hR)
  have hr : 0 < r := div_pos hmin (by norm_num)
  have hrd : 2*r ≤ d := by dsimp only [r]; nlinarith [min_le_left d (min a R)]
  have hra : 2*r ≤ a := by dsimp only [r]; nlinarith [(min_le_right d (min a R)).trans (min_le_left a R)]
  have hrR : r < R := by dsimp only [r]; nlinarith [(min_le_right d (min a R)).trans (min_le_right a R)]
  have hBU : ball b (2*r) ⊆ U := (ball_subset_ball hrd).trans hBd
  refine ⟨r,hr,hBU,hrR,?_⟩
  intro t ht
  have hle : domainMeasure U ≤ (volume : Measure Domain) := Measure.restrict_le_self
  have hμ : domainMeasure U (ball b (2*r)) ≤ ENNReal.ofReal δ :=
    (hle (ball b (2*r))).trans ((measure_mono (ball_subset_ball hra)).trans hμa.le)
  have he := hbound t ht (ball b (2*r)) measurableSet_ball hμ
  have he' : eLpNorm (F t) 2 (domainMeasure (ball b (2*r))) < ENNReal.ofReal ε := by
    simpa only [domainMeasure,Measure.restrict_restrict_of_subset hBU] using he
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  simpa only [ofReal_norm,OpenBallRestriction.enorm_map] using he'

end
end YangMillsUniqueness.Spatial.InteriorBallUniformSmallness
