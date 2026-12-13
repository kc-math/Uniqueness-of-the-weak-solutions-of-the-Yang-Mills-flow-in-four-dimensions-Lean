import YangMillsUniqueness.Geometry.PrincipalFrameCoordinates
import YangMillsUniqueness.Geometry.PartitionReferenceCoefficients
import YangMillsUniqueness.Spatial.SkewLieProjection

/-! Actual Lie-algebra-valued reference potentials from a geometric
adjoint frame cocycle. Their commutator action is exactly the already
constructed partition reference coefficient, not a new assumed operator. -/

namespace YangMillsUniqueness.Geometry.PrincipalReferenceCoefficients
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} [Fintype ι] {G : ClosedMatrixGroup rank}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  [∀ k, MemTrivializationAtlas (frames k)]
  (d : PrincipalFrameCocycle.Data G frames)
  (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun k => (frames k).baseSet))
  (j : ι) (p : M)

def potential (y : Domain) (i : Fin 4) : MatrixFiber rank :=
  ∑ k : ι, PartitionReferenceCoefficients.weight ρ p k y • PrincipalFrameCoordinates.potential d k j p y i

include hρ in
omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem potential_mem_lie {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames j) (frames j) p) (i : Fin 4) :
    potential d ρ j p y i ∈ G.lie := by
  apply G.lie.sum_mem
  intro k _
  by_cases hk : PartitionReferenceCoefficients.weight ρ p k y = 0
  · simp only [hk,zero_smul,zero_mul,mul_zero,sub_self]
    exact G.lie.zero_mem
  · have hxk := hρ k (subset_tsupport (ρ k) hk)
    have hyt := SmoothBundleFrame.source_target (frames j) (frames j) p hy
    have hxj := (SmoothBundleFrame.source_frames (frames j) (frames j) p hy).1
    have hkj : y ∈ SmoothBundleFrame.source (frames k) (frames j) p :=
      ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target hyt,hxk,hxj⟩,(chartAt Domain p).right_inv hyt⟩
    exact G.lie.smul_mem _ (PrincipalFrameCoordinates.potential_mem_lie d k j p hkj i)

include hρ in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem coefficient_action {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames j) (frames j) p)
    (i : Fin 4) (u : MatrixFiber rank) :
    PartitionReferenceCoefficients.coefficients frames ρ (frames j) p y i u = ⁅potential d ρ j p y i,u⁆ := by
  simp only [PartitionReferenceCoefficients.coefficients, sum_apply,
    smul_apply, potential, sum_lie, smul_lie]
  rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : PartitionReferenceCoefficients.weight ρ p k y = 0
  · simp only [hk,zero_smul,zero_mul,mul_zero,sub_self]
  · have hxk := hρ k (subset_tsupport (ρ k) hk)
    have hyt := SmoothBundleFrame.source_target (frames j) (frames j) p hy
    have hxj := (SmoothBundleFrame.source_frames (frames j) (frames j) p hy).1
    have hkj : y ∈ SmoothBundleFrame.source (frames k) (frames j) p :=
      ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target hyt,hxk,hxj⟩,(chartAt Domain p).right_inv hyt⟩
    rw [PrincipalFrameCoordinates.coefficient_action d k j p hkj i u]
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

include d hρ in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem preserves_lie {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames j) (frames j) p)
    (i : Fin 4) {u : MatrixFiber rank} (hu : u ∈ G.lie) :
    PartitionReferenceCoefficients.coefficients frames ρ (frames j) p y i u ∈ G.lie := by
  rw [coefficient_action d ρ hρ j p hy i u]
  exact G.bracket_mem (potential_mem_lie d ρ hρ j p hy i) hu

include d hρ in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem skew_adjoint {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames j) (frames j) p)
    (i : Fin 4) (u v : MatrixFiber rank) :
    inner ℝ (PartitionReferenceCoefficients.coefficients frames ρ (frames j) p y i u) v =
      -inner ℝ u (PartitionReferenceCoefficients.coefficients frames ρ (frames j) p y i v) := by
  rw [coefficient_action d ρ hρ j p hy i u,coefficient_action d ρ hρ j p hy i v]
  exact SkewLieProjection.inner_commutator_skew _ u v (G.lie_skew (potential_mem_lie d ρ hρ j p hy i))

end
end YangMillsUniqueness.Geometry.PrincipalReferenceCoefficients
