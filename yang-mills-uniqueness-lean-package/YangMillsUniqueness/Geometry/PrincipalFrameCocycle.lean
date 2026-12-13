import YangMillsUniqueness.Geometry.BundleFrameMetric
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-! Geometric adjoint reduction data: actual smooth group-valued frame
transitions, their cocycle, and their literal action on the vector bundle.
No connection transformation or compatibility statement is a field. -/

namespace YangMillsUniqueness.Geometry.PrincipalFrameCocycle
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} (G : ClosedMatrixGroup rank)
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]

structure Data where
  transition : ι → ι → M → MatrixFiber rank
  smooth : ∀ i j, ContMDiffOn I 𝓘(ℝ,MatrixFiber rank) (⊤ : ℕ∞) (transition i j)
    ((frames i).baseSet ∩ (frames j).baseSet)
  group_mem : ∀ i j x, x ∈ (frames i).baseSet ∩ (frames j).baseSet → transition i j x ∈ G.carrier
  cocycle : ∀ i j k x, x ∈ (frames i).baseSet → x ∈ (frames j).baseSet → x ∈ (frames k).baseSet →
    transition i k x = transition j k x * transition i j x
  action : ∀ i j x, x ∈ (frames i).baseSet ∩ (frames j).baseSet → ∀ u : MatrixFiber rank,
    (frames i).coordChangeL ℝ (frames j) x u = ClosedMatrixGroup.conjugate (transition i j x) u

omit [TopologicalSpace M] [ChartedSpace Domain M] [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)] [FiberBundle (MatrixFiber rank) E]
  [VectorBundle ℝ (MatrixFiber rank) E] [∀ i, MemTrivializationAtlas (frames i)] in
theorem conjugate_inner {Q : MatrixFiber rank} (hQ : Q ∈ G.carrier) (u v : MatrixFiber rank) :
    inner ℝ (ClosedMatrixGroup.conjugate Q u) (ClosedMatrixGroup.conjugate Q v) = inner ℝ u v := by
  unfold ClosedMatrixGroup.conjugate
  rw [MatrixFiber.inner_mul_right, MatrixFiber.transpose_transpose,
    mul_assoc (Q*v) (MatrixFiber.transpose Q) Q, G.left_inverse hQ, mul_one,
    MatrixFiber.inner_mul_left, ← mul_assoc (MatrixFiber.transpose Q) Q v, G.left_inverse hQ, one_mul]

theorem orthogonal_changes (d : Data G frames) : BundleFrameMetric.OrthogonalChanges frames := by
  intro i j x hx u v
  rw [d.action i j x hx u, d.action i j x hx v]
  exact conjugate_inner G (d.group_mem i j x hx) u v

end
end YangMillsUniqueness.Geometry.PrincipalFrameCocycle
