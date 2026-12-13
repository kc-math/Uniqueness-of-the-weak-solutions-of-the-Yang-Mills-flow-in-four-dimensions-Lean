import YangMillsUniqueness.Geometry.NormalizedHodgeCutoff
import YangMillsUniqueness.Geometry.NormalizedInteriorTransitionWindow

/-! A genuine smaller normalized chart window lies in the region
where the SAME Hodge cutoff is exactly one. Its positive radius and
its inclusion in the parent window are constructed explicitly. -/

namespace YangMillsUniqueness.Geometry.NormalizedCutoffCore
noncomputable section
open Bundle Manifold Set Metric Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r δ : ℝ}
  (d : NormalizedChartTransitionWindow.Data p q b r)
  (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)

def radius : ℝ := NormalizedHodgeCutoff.radius d s/4

theorem positive : 0<radius d s := div_pos (NormalizedHodgeCutoff.positive d s) (by norm_num)

theorem radius_lt : radius d s<d.radius := by
  have hc : NormalizedHodgeCutoff.radius d s≤d.radius/2 := min_le_left _ _
  have hp := NormalizedHodgeCutoff.positive d s
  unfold radius
  linarith [d.positive]

def window : NormalizedChartTransitionWindow.Data p q b r :=
  NormalizedInteriorTransitionWindow.restrict d (radius d s) (positive d s) (radius_lt d s)

theorem window_radius : (window d s).radius=radius d s := rfl

theorem subset : (NormalizedChartTransitionWindow.window (window d s)).U⊆
    (NormalizedChartTransitionWindow.window d).U := ball_subset_ball (radius_lt d s).le

theorem one {y : Domain} (hy : y∈(NormalizedChartTransitionWindow.window (window d s)).U) :
    NormalizedHodgeCutoff.cutoff d s y=1 := by
  apply NormalizedHodgeCutoff.one
  change dist y 0≤NormalizedHodgeCutoff.radius d s/2
  have hy' : dist y 0<radius d s := hy
  unfold radius at hy'
  linarith [NormalizedHodgeCutoff.positive d s]

end
end YangMillsUniqueness.Geometry.NormalizedCutoffCore
