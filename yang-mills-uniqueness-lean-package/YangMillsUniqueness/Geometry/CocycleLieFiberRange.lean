import YangMillsUniqueness.Geometry.CocycleCanonicalFrames
import YangMillsUniqueness.Geometry.GlobalWeakLieTensor

/-! The intrinsic adjoint Lie fiber is exactly the range of the actual
constructed smooth Lie bundle inclusion into the ambient matrix bundle. -/

namespace YangMillsUniqueness.Geometry.CocycleLieFiberRange
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [CompactSpace M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

theorem mem_fiber_iff (x : M) (v : CocycleCanonicalFrames.Ambient G c x) :
    v ∈ AdjointLieFiber.fiber (E := CocycleCanonicalFrames.Ambient G c) G x ↔
      (show MatrixFiber rank from v) ∈ G.lie := by
  let j := AdjointLieFiber.index (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) x
  have hj := AdjointLieFiber.index_mem (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) x
  rw [AdjointLieFiber.mem_iff G (CocycleCanonicalFrames.frameData G c) j hj]
  change (trivializationAt (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c) j.val).continuousLinearMapAt ℝ x v ∈ G.lie ↔ _
  rw [(CocycleAdjointBundles.ambientCore G c).trivializationAt_continuousLinearMapAt hj]
  let q := c.transition (c.indexAt x) (c.indexAt j.val) x
  change ClosedMatrixGroup.conjugate (G.mat q) v ∈ G.lie ↔ (show MatrixFiber rank from v) ∈ G.lie
  constructor
  · intro hv
    have hh := G.conjugate_mem (G.transpose_mem (G.mat_mem q)) hv
    have he : (GroupAdjointOperator.ambient (MatrixFiber.transpose (G.mat q))).comp (GroupAdjointOperator.ambient (G.mat q)) =
        ContinuousLinearMap.id ℝ (MatrixFiber rank) := by
      rw [GroupAdjointOperator.ambient_comp,G.left_inverse (G.mat_mem q),GroupAdjointOperator.ambient_one]
    have hu : ClosedMatrixGroup.conjugate (MatrixFiber.transpose (G.mat q)) (ClosedMatrixGroup.conjugate (G.mat q) v) = v :=
      congrArg (fun T : MatrixFiber rank →L[ℝ] MatrixFiber rank => T v) he
    rwa [hu] at hh
  · exact G.conjugate_mem (G.mat_mem q)

theorem fiber_eq_range (x : M) :
    AdjointLieFiber.fiber (E := CocycleCanonicalFrames.Ambient G c) G x =
      LinearMap.range (CocycleAdjointBundles.embed G c x).toLinearMap := by
  ext v
  rw [mem_fiber_iff G c]
  change (show MatrixFiber rank from v) ∈ G.lie ↔ ∃ u : (CocycleAdjointBundles.lieCore G c).Fiber x,
    CocycleAdjointBundles.embed G c x u = v
  constructor
  · intro hv
    exact ⟨⟨v,hv⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact u.property

end
end YangMillsUniqueness.Geometry.CocycleLieFiberRange
