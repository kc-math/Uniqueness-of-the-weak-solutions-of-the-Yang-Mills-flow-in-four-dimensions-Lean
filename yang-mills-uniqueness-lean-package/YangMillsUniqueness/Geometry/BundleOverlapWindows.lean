import YangMillsUniqueness.Geometry.BundleOverlapRegion
import YangMillsUniqueness.Geometry.CompactBundleCover

/-!
# Actual comparison windows cover every geometric overlap

Around each point of an overlap we construct a common coordinate ball,
a genuine bundle frame, and restrictions of both actual manifold chart
transitions. All hypotheses in the earlier closed-kernel atlas are
therefore realized locally, rather than postulated.
-/

namespace YangMillsUniqueness.Geometry.BundleOverlapWindows
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)]
  [FiberBundle (MatrixFiber rank) E]
  {ι : Type*} (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)

include hE in
theorem exists_window (i j : ι) {x : M} (hi : x ∈ (patches i).region) (hj : x ∈ (patches j).region) :
    ∃ o : Overlap centers patches frames i j, x ∈ BundleOverlapRegion.region o := by
  let f := trivializationAt (MatrixFiber rank) E x
  let V := ((patches i).region ∩ (patches j).region) ∩ f.baseSet
  have hV : IsOpen V := ((patches i).region_open.inter (patches j).region_open).inter f.open_baseSet
  have hxV : x ∈ V := ⟨⟨hi, hj⟩, mem_baseSet_trivializationAt _ _ x⟩
  obtain ⟨s, hxs, hsV⟩ := CompactBundleCover.exists_patch_in x hV hxV
  let S := chartAt Domain x '' (V ∩ (chartAt Domain x).source)
  have hS : IsOpen S := (chartAt Domain x).isOpen_image_of_subset_source
    (hV.inter (chartAt Domain x).open_source) inter_subset_right
  have hSV : MapsTo (chartAt Domain x).symm S V := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(chartAt Domain x).left_inv hz.2]
    exact hz.1
  have hframe (k : ι) {z : M} (hz : z ∈ (patches k).region) : z ∈ (frames k).baseSet := by
    have h := hE k ((patches k).mem_region_iff.mp hz).2
    rwa [(chartAt Domain (centers k)).left_inv ((patches k).region_source hz)] at h
  have hST : S ⊆ (chartAt Domain x).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chartAt Domain x).map_source hz.2
  have hKS : s.K ⊆ S := by
    intro y hy
    exact ⟨(chartAt Domain x).symm y, ⟨hsV hy, (chartAt Domain x).map_target (s.compact_target hy)⟩,
      (chartAt Domain x).right_inv (s.compact_target hy)⟩
  have hSi : S ⊆ (transition x (centers i)).source :=
    fun y hy => ⟨hST hy, (patches i).region_source (hSV hy).1.1⟩
  have hSj : S ⊆ (transition x (centers j)).source :=
    fun y hy => ⟨hST hy, (patches j).region_source (hSV hy).1.2⟩
  let l := (transition x (centers i)).restrOpen S hS
  let r := (transition x (centers j)).restrOpen S hS
  have hl : l.source ⊆ S := inter_subset_right
  have hr : r.source ⊆ S := inter_subset_right
  let o : Overlap centers patches frames i j := {
    center := x
    frame := f
    frame_mem := by dsimp [f]; infer_instance
    K := s.K
    U := s.U
    compact := s.compact
    nonempty := s.nonempty
    open_patch := s.open_patch
    patch_compact := s.patch_compact
    leftChart := l
    rightChart := r
    left_smooth := ((transition_smooth x (centers i)).of_le (by simp)).mono inter_subset_left
    left_inverse := ((inverse_transition_smooth x (centers i)).of_le (by simp)).mono inter_subset_left
    right_smooth := ((transition_smooth x (centers j)).of_le (by simp)).mono inter_subset_left
    right_inverse := ((inverse_transition_smooth x (centers j)).of_le (by simp)).mono inter_subset_left
    compact_left := fun y hy => ⟨hSi (hKS hy), hKS hy⟩
    compact_right := fun y hy => ⟨hSj (hKS hy), hKS hy⟩
    left_source := inter_subset_left
    right_source := inter_subset_left
    left_agrees := fun _ _ => rfl
    right_agrees := fun _ _ => rfl
    left_base := (chartAt Domain x).continuousOn_symm.mono (hl.trans hST)
    right_base := (chartAt Domain x).continuousOn_symm.mono (hr.trans hST)
    left_frame_domain := fun y hy => ⟨hframe i (hSV (hl hy)).1.1,
      (hSV (hl hy)).2⟩
    right_frame_domain := fun y hy => ⟨hframe j (hSV (hr hy)).1.2,
      (hSV (hr hy)).2⟩
    left_image := by
      rintro _ ⟨y, hy, rfl⟩
      exact ((patches i).mem_region_iff.mp (hsV (s.patch_compact hy)).1.1).2
    right_image := by
      rintro _ ⟨y, hy, rfl⟩
      exact ((patches j).mem_region_iff.mp (hsV (s.patch_compact hy)).1.2).2 }
  exact ⟨o, hxs⟩

end
end YangMillsUniqueness.Geometry.BundleOverlapWindows
