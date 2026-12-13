import YangMillsUniqueness.Geometry.NormalizedInteriorTransitionWindow
import YangMillsUniqueness.Spatial.CompactInteriorCutoff

/-! A constructed smooth physical outer cutoff equals one on the whole
inner normalized chart image and is compactly supported in the SAME ball. -/
namespace YangMillsUniqueness.Geometry.NormalizedOuterForcingCutoff
noncomputable section
open Bundle Manifold Spatial Set Metric Filter WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)

def compactImage : Set Domain :=
  NormalizedChartTransitionWindow.transition p q '' closedBall (0 : Domain) (d.radius/2)

theorem compactImage_compact : IsCompact (compactImage d) := by
  apply (isCompact_closedBall (0 : Domain) (d.radius/2)).image_of_continuousOn
  apply (NormalizedChartTransitionWindow.transition p q).continuousOn.mono
  exact (closedBall_subset_closedBall (by linarith [d.positive])).trans d.source

theorem compactImage_inside : compactImage d⊆ball b r := by
  rintro _ ⟨y,hy,rfl⟩
  exact d.image ⟨y,(closedBall_subset_ball (by linarith [d.positive])) hy,rfl⟩

def data : CompactInteriorCutoff.Data (compactImage d) (ball b r) :=
  CompactInteriorCutoff.data (compactImage_compact d) isOpen_ball (compactImage_inside d)

def cutoff : Domain → ℝ := (data d).value

theorem smooth : ContDiff ℝ (⊤ : ℕ∞) (cutoff d) := (data d).smooth
theorem compact_support : HasCompactSupport (cutoff d) := (data d).compact_support
theorem support_ball : tsupport (cutoff d)⊆ball b r := (data d).support_subset

theorem one_on_inner {x : Domain}
    (hx : x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).toWindow.image) :
    cutoff d x=1 := by
  obtain ⟨y,hy,rfl⟩ := hx
  apply (data d).one_on
  exact ⟨y,ball_subset_closedBall hy,rfl⟩

theorem nonneg (x : Domain) : 0≤cutoff d x := ((data d).range x).1
theorem le_one (x : Domain) : cutoff d x≤1 := ((data d).range x).2

end
end YangMillsUniqueness.Geometry.NormalizedOuterForcingCutoff
