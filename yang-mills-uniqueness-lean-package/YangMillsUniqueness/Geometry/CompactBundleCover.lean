import YangMillsUniqueness.Geometry.BundleChartRegion
import Mathlib.Topology.FiberBundle.Basic

/-!
# A finite relatively compact geometric bundle cover

Every point has an actual coordinate ball whose closed ball stays in
the chart and its bundle trivialization. Compactness selects finitely
many of these regions covering the manifold. No cover or local
norm-comparison hypothesis is supplied by the caller.
-/

namespace YangMillsUniqueness.Geometry.CompactBundleCover
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]

theorem exists_patch_in (p : M) {V : Set M} (hV : IsOpen V) (hp : p ∈ V) :
    ∃ s : Patch p, p ∈ s.region ∧ MapsTo (chartAt Domain p).symm s.K V := by
  let W := chartAt Domain p '' (V ∩ (chartAt Domain p).source)
  have ho : IsOpen W := (chartAt Domain p).isOpen_image_of_subset_source
    (hV.inter (chartAt Domain p).open_source) inter_subset_right
  have hc : chartAt Domain p p ∈ W := ⟨p, ⟨hp, mem_chart_source Domain p⟩, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hc)
  have hK : Metric.closedBall (chartAt Domain p p) (r / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hWT : W ⊆ (chartAt Domain p).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (chartAt Domain p).map_source hx.2
  let s : Patch p := {
    K := Metric.closedBall (chartAt Domain p p) (r / 2)
    compact := isCompact_closedBall _ _
    nonempty := ⟨_, Metric.mem_closedBall_self (by positivity)⟩
    compact_target := hK.trans hWT
    U := Metric.ball (chartAt Domain p p) (r / 2)
    open_patch := Metric.isOpen_ball
    patch_compact := Metric.ball_subset_closedBall }
  refine ⟨s, s.mem_region_iff.mpr ⟨mem_chart_source Domain p, Metric.mem_ball_self (by positivity)⟩, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hK hy
  rw [(chartAt Domain p).left_inv hx.2]
  exact hx.1

variable {rank : ℕ} {E : M → Type*}
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [FiberBundle (MatrixFiber rank) E]

theorem exists_bundle_patch (p : M) :
    ∃ s : Patch p, p ∈ s.region ∧
      MapsTo (chartAt Domain p).symm s.K (trivializationAt (MatrixFiber rank) E p).baseSet :=
  exists_patch_in p (trivializationAt (MatrixFiber rank) E p).open_baseSet
    (mem_baseSet_trivializationAt (MatrixFiber rank) E p)

def pointPatch (p : M) : Patch p := Classical.choose (exists_bundle_patch (rank := rank) (E := E) p)

theorem pointPatch_mem (p : M) : p ∈ (pointPatch (rank := rank) (E := E) p).region :=
  (Classical.choose_spec (exists_bundle_patch (rank := rank) (E := E) p)).1

theorem pointPatch_frame (p : M) : MapsTo (chartAt Domain p).symm (pointPatch (rank := rank) (E := E) p).K
    (trivializationAt (MatrixFiber rank) E p).baseSet :=
  (Classical.choose_spec (exists_bundle_patch (rank := rank) (E := E) p)).2

variable [CompactSpace M]

theorem exists_finite_cover : ∃ F : Finset M, ∀ x : M, ∃ p : F, x ∈ (pointPatch (rank := rank) (E := E) p).region := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M => (pointPatch (rank := rank) (E := E) p).region) (fun p => (pointPatch (rank := rank) (E := E) p).region_open)
    (show univ ⊆ ⋃ p : M, (pointPatch (rank := rank) (E := E) p).region from
      fun x _ => mem_iUnion.mpr ⟨x, pointPatch_mem (rank := rank) (E := E) x⟩)
  refine ⟨F, fun x => ?_⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact ⟨⟨p, hp⟩, hx⟩

def indices : Finset M := Classical.choose (exists_finite_cover (rank := rank) (E := E))
def centers (i : indices (rank := rank) (E := E)) : M := i.val
def patches (i : indices (rank := rank) (E := E)) : Patch (centers i) := pointPatch (rank := rank) (E := E) i.val
def frames (i : indices (rank := rank) (E := E)) : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E) :=
  trivializationAt (MatrixFiber rank) E i.val

instance frame_mem (i : indices (rank := rank) (E := E)) : MemTrivializationAtlas (frames i) := by
  dsimp [frames]
  infer_instance

theorem covers (x : M) : ∃ i : indices (rank := rank) (E := E), x ∈ (patches i).region :=
  Classical.choose_spec (exists_finite_cover (rank := rank) (E := E)) x

theorem frame_domain (i : indices (rank := rank) (E := E)) : MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet :=
  (pointPatch_frame (rank := rank) (E := E) i.val).mono (patches i).patch_compact Subset.rfl

end
end YangMillsUniqueness.Geometry.CompactBundleCover
