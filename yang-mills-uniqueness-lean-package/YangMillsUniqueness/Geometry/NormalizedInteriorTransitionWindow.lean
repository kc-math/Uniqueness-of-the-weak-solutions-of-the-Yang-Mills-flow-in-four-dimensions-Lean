import YangMillsUniqueness.Geometry.NormalizedChartTransitionWindow

/-! A smaller actual normalized window has its whole compact image
strictly inside the physical ball. This fixed image is independent of
the scalar test and supplies one common set of good flow times. -/

namespace YangMillsUniqueness.Geometry.NormalizedInteriorTransitionWindow
noncomputable section
open Bundle Manifold Set Metric Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)

def restrict (s : ℝ) (hs : 0<s) (hsd : s<d.radius) : NormalizedChartTransitionWindow.Data p q b r where
  radius := s
  positive := hs
  source := (closedBall_subset_closedBall hsd.le).trans d.source
  image := (image_mono (ball_subset_ball hsd.le)).trans d.image

def inner : NormalizedChartTransitionWindow.Data p q b r := restrict d (d.radius/2) (by linarith [d.positive]) (by linarith [d.positive])

theorem inner_radius : (inner d).radius=d.radius/2 := rfl

theorem compact_image : IsCompact ((NormalizedChartTransitionWindow.window (inner d)).chart ''
    (NormalizedChartTransitionWindow.window (inner d)).K) :=
  (NormalizedChartTransitionWindow.window (inner d)).compact.image_of_continuousOn
    ((NormalizedChartTransitionWindow.window (inner d)).chart.continuousOn.mono (inner d).source)

theorem compact_image_subset : (NormalizedChartTransitionWindow.window (inner d)).chart ''
    (NormalizedChartTransitionWindow.window (inner d)).K⊆ball b r := by
  rintro _ ⟨y,hy,rfl⟩
  apply d.image
  refine ⟨y,?_,rfl⟩
  exact (closedBall_subset_ball (by linarith [d.positive] : d.radius/2<d.radius)) hy

theorem compact_image_target : (NormalizedChartTransitionWindow.window (inner d)).chart ''
    (NormalizedChartTransitionWindow.window (inner d)).K⊆(chartAt Domain p).target := by
  rintro _ ⟨y,hy,rfl⟩
  exact (chartAt Domain p).map_source ((inner d).source hy).2

end
end YangMillsUniqueness.Geometry.NormalizedInteriorTransitionWindow
