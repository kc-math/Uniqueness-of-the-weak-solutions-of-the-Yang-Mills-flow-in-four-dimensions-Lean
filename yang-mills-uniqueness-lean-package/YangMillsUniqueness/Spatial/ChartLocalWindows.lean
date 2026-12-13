import YangMillsUniqueness.Spatial.NonlinearChartMeasure

/-!
# Compact chart windows in any prescribed open image neighborhood

The chart is kept literally unchanged. A smaller positive-radius ball
and its compact closed ball are chosen using continuity at the point.
Thus local Sobolev identities use the same global coordinate formula.
-/

namespace YangMillsUniqueness.Spatial.ChartLocalWindows
noncomputable section
open MeasureTheory Geometry Set Filter Metric WeakCoulombAlignment NonlinearChartMeasure
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

theorem exists_ball_window (w : Window) {x : Domain} (hx : x ∈ w.chart.source)
    {V : Set Domain} (hV : IsOpen V) (hy : w.chart x ∈ V) :
    ∃ (v : Window) (r : ℝ), 0 < r ∧ v.chart = w.chart ∧ v.U = ball x r ∧
      v.K = closedBall x r ∧ v.image ⊆ V := by
  have hn : w.chart.source ∩ w.chart ⁻¹' V ∈ 𝓝 x :=
    inter_mem (w.chart.open_source.mem_nhds hx)
      ((w.chart.continuousOn.continuousAt (w.chart.open_source.mem_nhds hx)).preimage_mem_nhds
        (hV.mem_nhds hy))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hn
  have hc : closedBall x (ε / 2) ⊆ w.chart.source ∩ w.chart ⁻¹' V :=
    (closedBall_subset_ball (by linarith)).trans hb
  let v : Window :=
    { chart := w.chart
      smooth := w.smooth
      inverse_smooth := w.inverse_smooth
      K := closedBall x (ε / 2)
      compact := isCompact_closedBall _ _
      nonempty := ⟨x, mem_closedBall_self (by positivity)⟩
      compact_source := fun y hy => (hc hy).1
      U := ball x (ε / 2)
      open_patch := isOpen_ball
      patch_compact := ball_subset_closedBall }
  refine ⟨v, ε / 2, by positivity, rfl, rfl, rfl, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hc (ball_subset_closedBall hy)).2

theorem exists_window (w : Window) {x : Domain} (hx : x ∈ w.chart.source)
    {V : Set Domain} (hV : IsOpen V) (hy : w.chart x ∈ V) :
    ∃ v : Window, v.chart = w.chart ∧ x ∈ v.U ∧ v.image ⊆ V := by
  obtain ⟨v, r, hr, hv, hU, _hK, hV⟩ := exists_ball_window w hx hV hy
  exact ⟨v, hv, hU.symm ▸ mem_ball_self hr, hV⟩

end
end YangMillsUniqueness.Spatial.ChartLocalWindows
