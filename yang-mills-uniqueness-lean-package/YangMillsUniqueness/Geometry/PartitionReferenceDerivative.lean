import YangMillsUniqueness.Geometry.BundleFlatDerivative
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A global reference derivative assembled from actual local flat derivatives

The smooth partition is subordinate to the actual frame domains. Its
sum-one identity derives the global Leibniz rule. No local or global
connection transformation law is postulated.
-/

namespace YangMillsUniqueness.Geometry.PartitionReferenceDerivative
noncomputable section
open Bundle Manifold Set Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} [Fintype ι]
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]
  (ρ : SmoothPartitionOfUnity ι I M univ)

def derivative (s : ∀ x, E x) (x : M) : TangentSpace I x →L[ℝ] E x :=
  ∑ i : ι, ρ i x • BundleFlatDerivative.flat (frames i) s x

omit [IsManifold I (⊤ : ℕ∞) M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem apply (s : ∀ x, E x) (x : M) (v : TangentSpace I x) :
    derivative frames ρ s x v = ∑ i : ι, ρ i x • BundleFlatDerivative.flat (frames i) s x v := by
  simp only [derivative, sum_apply, smul_apply]

variable (hρ : ρ.IsSubordinate (fun i => (frames i).baseSet))

include hρ in
omit [IsManifold I (⊤ : ℕ∞) M] in
theorem add {s t : ∀ x, E x}
    (hs : BundleFlatDerivative.Smooth (rank := rank) s) (ht : BundleFlatDerivative.Smooth (rank := rank) t) (x : M) :
    derivative frames ρ (fun y => s y + t y) x = derivative frames ρ s x + derivative frames ρ t x := by
  rw [derivative, derivative, derivative, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ρ i x = 0
  · simp only [hi, zero_smul, add_zero]
  · have hx : x ∈ (frames i).baseSet := hρ i (subset_tsupport _ hi)
    rw [BundleFlatDerivative.add (frames i) hs ht hx, smul_add]

include hρ in
omit [IsManifold I (⊤ : ℕ∞) M] in
theorem leibniz {s : ∀ x, E x} (hs : BundleFlatDerivative.Smooth (rank := rank) s)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ) (x : M) (v : TangentSpace I x) :
    derivative frames ρ (fun y => φ y • s y) x v =
      ManifoldVectorDerivative.derivative φ x v • s x + φ x • derivative frames ρ s x v := by
  have ht (i : ι) : ρ i x • BundleFlatDerivative.flat (frames i) (fun y => φ y • s y) x v =
      ρ i x • (ManifoldVectorDerivative.derivative φ x v • s x) +
        φ x • (ρ i x • BundleFlatDerivative.flat (frames i) s x v) := by
    by_cases hi : ρ i x = 0
    · simp only [hi, zero_smul, smul_zero, add_zero]
    · have hx : x ∈ (frames i).baseSet := hρ i (subset_tsupport _ hi)
      rw [BundleFlatDerivative.leibniz (frames i) hs hφ hx v, smul_add, smul_comm (ρ i x) (φ x)]
  have hsum : ∑ i : ι, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  rw [apply]
  simp_rw [ht]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul, ← Finset.smul_sum, ← apply]

end
end YangMillsUniqueness.Geometry.PartitionReferenceDerivative
