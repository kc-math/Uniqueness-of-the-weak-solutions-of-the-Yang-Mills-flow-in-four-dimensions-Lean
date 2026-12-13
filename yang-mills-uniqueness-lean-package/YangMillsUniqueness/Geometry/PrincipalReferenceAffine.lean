import YangMillsUniqueness.Geometry.PrincipalReferenceCoefficients
import YangMillsUniqueness.Geometry.PrincipalCocycleDifferential

/-! The constructed actual Lie-valued potentials satisfy the full
principal connection change law, not merely its adjoint action. -/

namespace YangMillsUniqueness.Geometry.PrincipalReferenceAffine
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] {G : ClosedMatrixGroup rank}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  [∀ k, MemTrivializationAtlas (frames k)]
  (d : PrincipalFrameCocycle.Data G frames)
  (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun k => (frames k).baseSet))
  (j m : ι) (p : M)

include hρ in
theorem affine {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames j) (frames m) p) (i : Fin 4) :
    PrincipalReferenceCoefficients.potential d ρ m p y i =
      PrincipalFrameCoordinates.potential d j m p y i +
        ClosedMatrixGroup.conjugate (PrincipalFrameCoordinates.coordinate d j m p y)
          (PrincipalReferenceCoefficients.potential d ρ j p y i) := by
  have hyt := SmoothBundleFrame.source_target (frames j) (frames m) p hy
  have hx := SmoothBundleFrame.source_frames (frames j) (frames m) p hy
  have he (k : ι) : PartitionReferenceCoefficients.weight ρ p k y • PrincipalFrameCoordinates.potential d k m p y i =
      PartitionReferenceCoefficients.weight ρ p k y •
        (PrincipalFrameCoordinates.potential d j m p y i +
          ClosedMatrixGroup.conjugate (PrincipalFrameCoordinates.coordinate d j m p y) (PrincipalFrameCoordinates.potential d k j p y i)) := by
    by_cases hk : PartitionReferenceCoefficients.weight ρ p k y = 0
    · simp only [hk,zero_smul]
    · have hxk := hρ k (subset_tsupport (ρ k) hk)
      have hkj : y ∈ SmoothBundleFrame.source (frames k) (frames j) p :=
        ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target hyt,hxk,hx.1⟩,(chartAt Domain p).right_inv hyt⟩
      rw [PrincipalCocycleDifferential.potential_chain d k j m p hkj hy i]
  have hsum : ∑ k : ι, PartitionReferenceCoefficients.weight ρ p k y = 1 := by
    simpa only [PartitionReferenceCoefficients.weight,finsum_eq_sum_of_fintype] using
      ρ.sum_eq_one (mem_univ ((chartAt Domain p).symm y))
  simp only [PrincipalReferenceCoefficients.potential]
  simp_rw [he,smul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_smul,hsum,one_smul]
  simp only [ClosedMatrixGroup.conjugate,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc]

end
end YangMillsUniqueness.Geometry.PrincipalReferenceAffine
