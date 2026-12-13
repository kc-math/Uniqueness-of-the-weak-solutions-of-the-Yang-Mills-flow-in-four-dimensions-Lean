import YangMillsUniqueness.Geometry.AdjointLieFiber
import YangMillsUniqueness.Reuse.RealCommutator

/-! The actual bounded bilinear commutator in each adjoint ambient fiber.
Principal frame covariance makes its coordinate expression independent
of the valid adapted frame. No separate bracket-compatibility contract is
supplied. The intrinsic proper-Lie fibers are closed under this bracket. -/

namespace YangMillsUniqueness.Geometry.PrincipalBundleBracket
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {rank : ℕ}

theorem conjugate_bracket (G : ClosedMatrixGroup rank) {Q : MatrixFiber rank} (hQ : Q∈G.carrier)
    (X Y : MatrixFiber rank) :
    ClosedMatrixGroup.conjugate Q ⁅X,Y⁆=⁅ClosedMatrixGroup.conjugate Q X,ClosedMatrixGroup.conjugate Q Y⁆ := by
  have hm (A B : MatrixFiber rank) : ClosedMatrixGroup.conjugate Q A*ClosedMatrixGroup.conjugate Q B=
      ClosedMatrixGroup.conjugate Q (A*B) := by
    change Q*A*MatrixFiber.transpose Q*(Q*B*MatrixFiber.transpose Q)=Q*(A*B)*MatrixFiber.transpose Q
    calc
      _ = Q*A*(MatrixFiber.transpose Q*Q)*B*MatrixFiber.transpose Q := by noncomm_ring
      _ = _ := by rw [G.left_inverse hQ]; noncomm_ring
  have hs : ClosedMatrixGroup.conjugate Q (X*Y-Y*X)=
      ClosedMatrixGroup.conjugate Q (X*Y)-ClosedMatrixGroup.conjugate Q (Y*X) := by
    simp only [ClosedMatrixGroup.conjugate,mul_sub,sub_mul]
  change ClosedMatrixGroup.conjugate Q (X*Y-Y*X)=
    ClosedMatrixGroup.conjugate Q X*ClosedMatrixGroup.conjugate Q Y-
      ClosedMatrixGroup.conjugate Q Y*ClosedMatrixGroup.conjugate Q X
  rw [hs,hm,hm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)

def inFrame (j : Index (rank := rank) (E := E)) (x : M) : E x →L[ℝ] E x →L[ℝ] E x :=
  ((ContinuousLinearMap.compL ℝ (E x) (MatrixFiber rank) (E x)) ((CompactBundleCover.frames j).symmL ℝ x)).comp
    ((Reuse.realCommutator (V := MatrixFiber rank)).bilinearComp
      ((CompactBundleCover.frames j).continuousLinearMapAt ℝ x)
      ((CompactBundleCover.frames j).continuousLinearMapAt ℝ x))

theorem inFrame_coordinates (j : Index (rank := rank) (E := E)) {x : M}
    (hx : x∈(CompactBundleCover.frames j).baseSet) (u v : E x) :
    (CompactBundleCover.frames j).continuousLinearMapAt ℝ x (inFrame j x u v)=
      ⁅(CompactBundleCover.frames j).continuousLinearMapAt ℝ x u,
        (CompactBundleCover.frames j).continuousLinearMapAt ℝ x v⁆ := by
  change (CompactBundleCover.frames j).continuousLinearMapAt ℝ x ((CompactBundleCover.frames j).symmL ℝ x _)=_
  rw [(CompactBundleCover.frames j).continuousLinearMapAt_symmL hx]
  rfl

def bracket (x : M) : E x →L[ℝ] E x →L[ℝ] E x :=
  inFrame (AdjointLieFiber.index (rank := rank) (E := E) x) x

variable (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
theorem coordinates (j : Index (rank := rank) (E := E)) {x : M}
    (hx : x∈(CompactBundleCover.frames j).baseSet) (u v : E x) :
    (CompactBundleCover.frames j).continuousLinearMapAt ℝ x (bracket (rank := rank) (E := E) x u v)=
      ⁅(CompactBundleCover.frames j).continuousLinearMapAt ℝ x u,
        (CompactBundleCover.frames j).continuousLinearMapAt ℝ x v⁆ := by
  let k := AdjointLieFiber.index (rank := rank) (E := E) x
  have hk := AdjointLieFiber.index_mem (rank := rank) (E := E) x
  have ht := BundleFrameLpTransport.frame_coordinate (CompactBundleCover.frames k) (CompactBundleCover.frames j)
    ⟨hk,hx⟩ (inFrame k x u v)
  have hu := BundleFrameLpTransport.frame_coordinate (CompactBundleCover.frames k) (CompactBundleCover.frames j) ⟨hk,hx⟩ u
  have hv := BundleFrameLpTransport.frame_coordinate (CompactBundleCover.frames k) (CompactBundleCover.frames j) ⟨hk,hx⟩ v
  rw [inFrame_coordinates k hk u v,d.action k j x ⟨hk,hx⟩] at ht
  rw [d.action k j x ⟨hk,hx⟩] at hu hv
  exact ht.symm.trans ((conjugate_bracket G (d.group_mem k j x ⟨hk,hx⟩) _ _).trans (by rw [hu,hv]))

include d in
theorem mem_lie {x : M} {u v : E x}
    (hu : u∈AdjointLieFiber.fiber (E := E) G x) (hv : v∈AdjointLieFiber.fiber (E := E) G x) :
    bracket (rank := rank) (E := E) x u v∈AdjointLieFiber.fiber (E := E) G x := by
  let j := AdjointLieFiber.index (rank := rank) (E := E) x
  have hj := AdjointLieFiber.index_mem (rank := rank) (E := E) x
  apply (AdjointLieFiber.mem_iff G d j hj _).mpr
  rw [coordinates G d j hj]
  exact G.bracket_mem ((AdjointLieFiber.mem_iff G d j hj _).mp hu) ((AdjointLieFiber.mem_iff G d j hj _).mp hv)

end
end YangMillsUniqueness.Geometry.PrincipalBundleBracket
