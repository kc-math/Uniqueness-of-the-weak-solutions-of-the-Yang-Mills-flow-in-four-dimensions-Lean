import YangMillsUniqueness.Geometry.PartitionReferenceDerivative
import YangMillsUniqueness.Geometry.CompactBundleCover

/-!
# A constructed global reference derivative on a compact smooth bundle

Compactness constructs the actual finite bundle chart cover. Mathlib's
smooth partition theorem supplies weights supported in those regions.
The reference operator is then a finite sum of actual frame derivatives;
additivity and the full global Leibniz identity are proved.

This module does not yet identify the operator's local coefficient
connection with its extension to the completed weak one-form graphs.
-/

namespace YangMillsUniqueness.Geometry.CompactReferenceDerivative
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

omit [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem exists_partition : ∃ ρ : SmoothPartitionOfUnity (CompactBundleCover.indices (rank := rank) (E := E)) I M univ,
    ρ.IsSubordinate (fun i => (CompactBundleCover.patches (rank := rank) (E := E) i).region) := by
  apply SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ _
    (fun i => (CompactBundleCover.patches (rank := rank) (E := E) i).region_open)
  intro x _
  exact mem_iUnion.mpr (CompactBundleCover.covers (rank := rank) (E := E) x)

def partition : SmoothPartitionOfUnity (CompactBundleCover.indices (rank := rank) (E := E)) I M univ :=
  Classical.choose (exists_partition (rank := rank) (E := E))

omit [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem partition_regions : (partition (rank := rank) (E := E)).IsSubordinate
    (fun i => (CompactBundleCover.patches (rank := rank) (E := E) i).region) :=
  Classical.choose_spec (exists_partition (rank := rank) (E := E))

omit [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem partition_frames : (partition (rank := rank) (E := E)).IsSubordinate
    (fun i => (CompactBundleCover.frames (rank := rank) (E := E) i).baseSet) := by
  intro i x hx
  obtain ⟨y, hy, rfl⟩ := partition_regions (rank := rank) (E := E) i hx
  exact CompactBundleCover.frame_domain (rank := rank) (E := E) i hy

def derivative (s : ∀ x, E x) (x : M) : TangentSpace I x →L[ℝ] E x :=
  PartitionReferenceDerivative.derivative (CompactBundleCover.frames (rank := rank) (E := E))
    (partition (rank := rank) (E := E)) s x

theorem add {s t : ∀ x, E x}
    (hs : BundleFlatDerivative.Smooth (rank := rank) s) (ht : BundleFlatDerivative.Smooth (rank := rank) t) (x : M) :
    derivative (rank := rank) (fun y => s y + t y) x = derivative (rank := rank) s x + derivative (rank := rank) t x :=
  PartitionReferenceDerivative.add _ _ (partition_frames (rank := rank) (E := E)) hs ht x

theorem leibniz {s : ∀ x, E x} (hs : BundleFlatDerivative.Smooth (rank := rank) s)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ) (x : M) (v : TangentSpace I x) :
    derivative (rank := rank) (fun y => φ y • s y) x v =
      ManifoldVectorDerivative.derivative φ x v • s x + φ x • derivative (rank := rank) s x v :=
  PartitionReferenceDerivative.leibniz _ _ (partition_frames (rank := rank) (E := E)) hs hφ x v

theorem const_smul {s : ∀ x, E x} (hs : BundleFlatDerivative.Smooth (rank := rank) s) (c : ℝ) (x : M) :
    derivative (rank := rank) (fun y => c • s y) x = c • derivative (rank := rank) s x := by
  ext v
  have hd : ManifoldVectorDerivative.derivative (fun _ : M => c) x = 0 := mfderiv_const
  have h := leibniz hs (φ := fun _ => c) contMDiff_const x v
  rw [hd, zero_apply, zero_smul, zero_add] at h
  exact h

end
end YangMillsUniqueness.Geometry.CompactReferenceDerivative
