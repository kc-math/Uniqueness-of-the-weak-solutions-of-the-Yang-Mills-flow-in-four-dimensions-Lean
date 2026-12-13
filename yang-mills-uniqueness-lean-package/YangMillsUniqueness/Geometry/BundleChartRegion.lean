import YangMillsUniqueness.Geometry.IntrinsicMetricPatch

/-!
# Actual manifold regions of the compact coordinate patches

The inverse-chart image is open and its forward-chart image is exactly
the original coordinate patch. These are set identities, not assertions
up to measure zero.
-/

namespace YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open ManifoldTangentMetric
open scoped Bundle ContDiff Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

def region : Set M := (chartAt Domain p).symm '' s.U

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem region_open : IsOpen s.region :=
  (chartAt Domain p).symm.isOpen_image_of_subset_source s.open_patch s.patch_target

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem region_source : s.region ⊆ (chartAt Domain p).source := by
  rintro _ ⟨y, hy, rfl⟩
  exact (chartAt Domain p).map_target (s.patch_target hy)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem chart_region : chartAt Domain p '' s.region = s.U := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    rwa [(chartAt Domain p).right_inv (s.patch_target hz)]
  · intro hy
    exact ⟨(chartAt Domain p).symm y, ⟨y, hy, rfl⟩, (chartAt Domain p).right_inv (s.patch_target hy)⟩

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem mem_region_iff {x : M} : x ∈ s.region ↔ x ∈ (chartAt Domain p).source ∧ chartAt Domain p x ∈ s.U := by
  constructor
  · intro hx
    exact ⟨s.region_source hx, s.chart_region ▸ mem_image_of_mem _ hx⟩
  · rintro ⟨hx, hy⟩
    exact ⟨chartAt Domain p x, hy, (chartAt Domain p).left_inv hx⟩

end
end YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
