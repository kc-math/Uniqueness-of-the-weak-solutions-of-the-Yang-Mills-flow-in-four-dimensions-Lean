import YangMillsUniqueness.Geometry.FlatReferenceFrameChange
import YangMillsUniqueness.Geometry.PartitionReferenceCoefficients

/-!
# Affine transformation of the actual partition reference connection

Every nonzero partition weight lies in its source frame domain. The
actual finite sum and its sum-one law therefore transport the proved
flat-reference affine law to the constructed global reference.
-/

namespace YangMillsUniqueness.Geometry.PartitionReferenceFrameChange
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric PartitionReferenceCoefficients
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} [Fintype ι]
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ k, MemTrivializationAtlas (frames k)]
  (ρ : SmoothPartitionOfUnity ι I M univ)
  (hρ : ρ.IsSubordinate (fun k => (frames k).baseSet))
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] (p : M)

include hρ in
theorem affine {y : Domain} (hy : y ∈ SmoothBundleFrame.source e f p) (i : Fin 4) (u : MatrixFiber rank) :
    coefficients frames ρ f p y i (SmoothBundleFrame.field e f p y u) +
      SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i u =
      SmoothBundleFrame.field e f p y (coefficients frames ρ e p y i u) := by
  have hsum : ∑ k : ι, weight ρ p k y = 1 := by
    simpa only [weight, finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ ((chartAt Domain p).symm y))
  have ht (k : ι) : weight ρ p k y •
      (LocalFrameReferenceH1.coefficients (frames k) f p y i (SmoothBundleFrame.field e f p y u) +
        SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i u) =
      weight ρ p k y • SmoothBundleFrame.field e f p y (LocalFrameReferenceH1.coefficients (frames k) e p y i u) := by
    by_cases hk : weight ρ p k y = 0
    · simp only [hk, zero_smul]
    · have hxh := hρ k (subset_tsupport (ρ k) hk)
      have hhe := BundleFrameCocycle.source_of_target (frames k) e p (SmoothBundleFrame.source_target e f p hy)
        ⟨hxh, (SmoothBundleFrame.source_frames e f p hy).1⟩
      exact congrArg (fun v : MatrixFiber rank => weight ρ p k y • v)
        (FlatReferenceFrameChange.affine (frames k) e f p hhe hy i u)
  simp only [coefficients, sum_apply, smul_apply]
  calc
    (∑ k : ι, weight ρ p k y • LocalFrameReferenceH1.coefficients (frames k) f p y i (SmoothBundleFrame.field e f p y u)) +
        SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i u =
      ∑ k : ι, weight ρ p k y • (LocalFrameReferenceH1.coefficients (frames k) f p y i (SmoothBundleFrame.field e f p y u) +
        SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i u) := by
          simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul]
    _ = ∑ k : ι, weight ρ p k y • SmoothBundleFrame.field e f p y (LocalFrameReferenceH1.coefficients (frames k) e p y i u) :=
      Finset.sum_congr rfl (fun k _ => ht k)
    _ = _ := by simp only [map_sum, map_smul]

end
end YangMillsUniqueness.Geometry.PartitionReferenceFrameChange
