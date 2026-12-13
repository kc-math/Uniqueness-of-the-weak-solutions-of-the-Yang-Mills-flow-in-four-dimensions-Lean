import YangMillsUniqueness.Geometry.CompactReferenceMetric
import YangMillsUniqueness.Geometry.CompactPrincipalReference

/-! The actual adjoint Lie subspace of each ambient bundle fiber.
Membership is independent of the valid adapted frame and defines a
closed submodule of the actual fiber, not a coordinate-only predicate. -/

namespace YangMillsUniqueness.Geometry.AdjointLieFiber
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]

def index (x : M) : CompactBundleCover.indices (rank := rank) (E := E) :=
  Classical.choose (CompactReferenceMetric.frameCover (rank := rank) (E := E) x)

omit [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E] in
theorem index_mem (x : M) : x ∈ (CompactBundleCover.frames (index (rank := rank) (E := E) x)).baseSet :=
  Classical.choose_spec (CompactReferenceMetric.frameCover (rank := rank) (E := E) x)

variable (G : ClosedMatrixGroup rank)

def fiber (x : M) : Submodule ℝ (E x) :=
  G.lie.comap ((CompactBundleCover.frames (index (rank := rank) (E := E) x)).continuousLinearMapAt ℝ x).toLinearMap

theorem isClosed (x : M) : IsClosed (fiber (E := E) G x : Set (E x)) :=
  G.closed_lie.preimage ((CompactBundleCover.frames (index (rank := rank) (E := E) x)).continuousLinearMapAt ℝ x).continuous

variable (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
theorem mem_iff (j : CompactBundleCover.indices (rank := rank) (E := E)) {x : M}
    (hx : x ∈ (CompactBundleCover.frames j).baseSet) (v : E x) :
    v ∈ fiber (E := E) G x ↔ (CompactBundleCover.frames j).continuousLinearMapAt ℝ x v ∈ G.lie := by
  let k := index (rank := rank) (E := E) x
  have hk := index_mem (rank := rank) (E := E) x
  change (CompactBundleCover.frames k).continuousLinearMapAt ℝ x v ∈ G.lie ↔ _
  constructor
  · intro hv
    have he := BundleFrameLpTransport.frame_coordinate (CompactBundleCover.frames k) (CompactBundleCover.frames j) ⟨hk,hx⟩ v
    rw [d.action k j x ⟨hk,hx⟩] at he
    rw [← he]
    exact G.conjugate_mem (d.group_mem k j x ⟨hk,hx⟩) hv
  · intro hv
    have he := BundleFrameLpTransport.frame_coordinate (CompactBundleCover.frames j) (CompactBundleCover.frames k) ⟨hx,hk⟩ v
    rw [d.action j k x ⟨hx,hk⟩] at he
    rw [← he]
    exact G.conjugate_mem (d.group_mem j k x ⟨hx,hk⟩) hv

end
end YangMillsUniqueness.Geometry.AdjointLieFiber
