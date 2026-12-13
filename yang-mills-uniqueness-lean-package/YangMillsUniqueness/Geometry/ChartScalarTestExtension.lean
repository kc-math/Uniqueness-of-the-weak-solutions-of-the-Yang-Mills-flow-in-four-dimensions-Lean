import YangMillsUniqueness.Geometry.SmoothOneFormLift

/-! Extend an arbitrary smooth Euclidean scalar test compactly supported
inside a genuine chart by zero to the manifold. Its smoothness and compact
support across the chart boundary are derived from the same support set. -/

namespace YangMillsUniqueness.Geometry.ChartScalarTestExtension
noncomputable section
open Bundle Manifold Set Function Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxHeartbeats 1400000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] (p : M)

def pullback (η : Domain → ℝ) (x : M) : ℝ := by
  classical
  exact ((chartAt Domain p).source).indicator (fun z => η (chartAt Domain p z)) x

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
theorem pullback_of_mem (η : Domain → ℝ) {x : M} (hx : x ∈ (chartAt Domain p).source) :
    pullback p η x=η (chartAt Domain p x) := indicator_of_mem hx _

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
theorem pullback_inverse (η : Domain → ℝ) {y : Domain} (hy : y ∈ (chartAt Domain p).target) :
    pullback p η ((chartAt Domain p).symm y)=η y := by
  rw [pullback_of_mem p η ((chartAt Domain p).map_target hy),(chartAt Domain p).right_inv hy]

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
theorem support_subset (η : Domain → ℝ) :
    support (pullback p η) ⊆ (chartAt Domain p).symm '' tsupport η := by
  classical
  intro x hx
  change pullback p η x≠0 at hx
  have hsource : x ∈ (chartAt Domain p).source := by
    by_contra h
    exact hx (indicator_of_notMem h _)
  have hη : η (chartAt Domain p x)≠0 := by
    rwa [pullback_of_mem p η hsource] at hx
  exact ⟨chartAt Domain p x,subset_tsupport η hη,(chartAt Domain p).left_inv hsource⟩

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem tsupport_subset (η : Domain → ℝ) (hcompact : HasCompactSupport η)
    (htarget : tsupport η ⊆ (chartAt Domain p).target) :
    tsupport (pullback p η) ⊆ (chartAt Domain p).symm '' tsupport η := by
  have hK : IsCompact ((chartAt Domain p).symm '' tsupport η) :=
    hcompact.image_of_continuousOn ((chartAt Domain p).symm.continuousOn.mono htarget)
  exact closure_minimal (support_subset p η) hK.isClosed

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem compact_support (η : Domain → ℝ) (hcompact : HasCompactSupport η)
    (htarget : tsupport η ⊆ (chartAt Domain p).target) : HasCompactSupport (pullback p η) :=
  (hcompact.image_of_continuousOn ((chartAt Domain p).symm.continuousOn.mono htarget)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_subset p η hcompact htarget)

theorem smooth (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcompact : HasCompactSupport η) (htarget : tsupport η ⊆ (chartAt Domain p).target) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (pullback p η) := by
  apply contMDiff_of_tsupport
  intro x hx
  obtain ⟨y,hy,rfl⟩ := tsupport_subset p η hcompact htarget hx
  have hxsource := (chartAt Domain p).map_target (htarget hy)
  have hlocal := hη.contMDiff.contMDiffAt.comp ((chartAt Domain p).symm y)
    ((contMDiffOn_chart (x := p) _ hxsource).contMDiffAt ((chartAt Domain p).open_source.mem_nhds hxsource))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(chartAt Domain p).open_source.mem_nhds hxsource] with z hz
  exact pullback_of_mem p η hz

end
end YangMillsUniqueness.Geometry.ChartScalarTestExtension
