import YangMillsUniqueness.Geometry.BundleAtlasH1Space
import YangMillsUniqueness.Geometry.BundleChartRegion

/-! Every admitted atlas comparison window is an actual metric patch;
its manifold region lies in the two local patch regions. -/

namespace YangMillsUniqueness.Geometry.BundleOverlapRegion
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)]
  [FiberBundle (MatrixFiber rank) E]
  {ι : Type*} {centers : ι → M} {patches : ∀ i, Patch (centers i)}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  {i j : ι} (o : Overlap centers patches frames i j)

def patch : Patch o.center where
  K := o.K
  compact := o.compact
  nonempty := o.nonempty
  compact_target := fun _ hy => (o.left_source (o.compact_left hy)).1
  U := o.U
  open_patch := o.open_patch
  patch_compact := o.patch_compact

def region : Set M := (patch o).region

theorem region_open : IsOpen (region o) := (patch o).region_open

theorem region_left : region o ⊆ (patches i).region := by
  rintro x ⟨y, hy, rfl⟩
  have hs := o.left_source (o.compact_left (o.patch_compact hy))
  have hi := o.left_image (mem_image_of_mem o.leftChart hy)
  rw [o.left_agrees (o.compact_left (o.patch_compact hy))] at hi
  exact (patches i).mem_region_iff.mpr ⟨hs.2, hi⟩

theorem region_right : region o ⊆ (patches j).region := by
  rintro x ⟨y, hy, rfl⟩
  have hs := o.right_source (o.compact_right (o.patch_compact hy))
  have hi := o.right_image (mem_image_of_mem o.rightChart hy)
  rw [o.right_agrees (o.compact_right (o.patch_compact hy))] at hi
  exact (patches j).mem_region_iff.mpr ⟨hs.2, hi⟩

end
end YangMillsUniqueness.Geometry.BundleOverlapRegion
