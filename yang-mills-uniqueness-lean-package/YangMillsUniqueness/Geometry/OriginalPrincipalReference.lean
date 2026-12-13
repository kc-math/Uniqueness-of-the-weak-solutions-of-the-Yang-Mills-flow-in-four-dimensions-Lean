import YangMillsUniqueness.Geometry.CocycleCanonicalFrames
import YangMillsUniqueness.Geometry.CompactReferenceWeakH1
import YangMillsUniqueness.Geometry.PrincipalReferenceAffine

/-! The SAME canonical partition reference potential in EVERY original
principal frame. Neither an affine law nor a desired frame action is an
input: the original cocycle and its actual derivatives construct both. -/
namespace YangMillsUniqueness.Geometry.OriginalPrincipalReference
noncomputable section
open Bundle Manifold Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def frame (i : ι) := (CocycleAdjointBundles.ambientCore G c).localTriv i

instance frame_mem (i : ι) : MemTrivializationAtlas (frame G c i) where
  out := ⟨i,rfl⟩

/-- The full original frame datum comes from the actual original cocycle. -/
def frameData : PrincipalFrameCocycle.Data G (frame G c) where
  transition i j x := G.mat (c.transition i j x)
  smooth i j := c.smooth i j
  group_mem i j x _ := G.mat_mem (c.transition i j x)
  cocycle i j k x hi hj hk := by
    have he := congrArg G.mat (c.cocycle i j k x hi hj hk)
    simpa only [G.mat_mul] using he
  action i j x hx u := (CocycleAdjointBundles.ambientCore G c).localTriv_coordChange_eq i j hx u

variable [CompactSpace M]
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => CompactBundleCover.indices (rank := rank) (E := AmbientFiber)
local notation "canonicalFrames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "label" => CocycleCanonicalFrames.frameIndex G c

theorem canonical_frame_eq (k : J) : canonicalFrames k=frame G c (label k) := rfl

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
local notation "partition" => CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber)
local notation "subordinate" => CompactReferenceDerivative.partition_frames (rank := rank) (E := AmbientFiber)

/-- SAME canonical weights, genuine original-frame logarithmic derivatives. -/
def potential (i : ι) (p : M) (y : Domain) (a : Fin 4) : MatrixFiber rank :=
  ∑ k : J,PartitionReferenceCoefficients.weight partition p k y •
    PrincipalFrameCoordinates.potential (frameData G c) (label k) i p y a

/-- Canonical specialization is literally the OLD reference potential. -/
theorem canonical_potential (j : J) (p : M) (y : Domain) (a : Fin 4) :
    potential G c (label j) p y a=
      PrincipalReferenceCoefficients.potential (CocycleCanonicalFrames.frameData G c) partition j p y a := rfl

private theorem weighted_source {i : ι} {p : M} {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frame G c i) (frame G c i) p)
    (k : J) (hk : PartitionReferenceCoefficients.weight partition p k y≠0) :
    y∈SmoothBundleFrame.source (frame G c (label k)) (frame G c i) p := by
  have hxk := subordinate k (subset_tsupport (partition k) hk)
  have hyt := SmoothBundleFrame.source_target (frame G c i) (frame G c i) p hy
  have hxi := (SmoothBundleFrame.source_frames (frame G c i) (frame G c i) p hy).1
  change (chartAt Domain p).symm y∈(frame G c (label k)).baseSet at hxk
  exact ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target hyt,hxk,hxi⟩,
    (chartAt Domain p).right_inv hyt⟩

/-- The actual arbitrary-frame reference operator is its commutator. -/
theorem coefficient_action (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frame G c i) (frame G c i) p)
    (a : Fin 4) (q : MatrixFiber rank) :
    CompactReferenceWeakH1.coefficients (frame G c i) p y a q=⁅potential G c i p y a,q⁆ := by
  simp only [CompactReferenceWeakH1.coefficients,PartitionReferenceCoefficients.coefficients,
    sum_apply,smul_apply,potential,sum_lie,smul_lie]
  rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : PartitionReferenceCoefficients.weight partition p k y=0
  · simp only [hk,zero_smul,zero_mul,mul_zero,sub_self]
  · change PartitionReferenceCoefficients.weight partition p k y •
        LocalFrameReferenceH1.coefficients (frame G c (label k)) (frame G c i) p y a q=_
    rw [PrincipalFrameCoordinates.coefficient_action (frameData G c) (label k) i p
      (weighted_source G c hy k hk) a q]
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem potential_mem_lie (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frame G c i) (frame G c i) p) (a : Fin 4) :
    potential G c i p y a∈G.lie := by
  apply G.lie.sum_mem
  intro k _
  by_cases hk : PartitionReferenceCoefficients.weight partition p k y=0
  · simp only [hk,zero_smul,zero_mul,mul_zero,sub_self]
    exact G.lie.zero_mem
  · exact G.lie.smul_mem _ (PrincipalFrameCoordinates.potential_mem_lie
      (frameData G c) (label k) i p (weighted_source G c hy k hk) a)

private theorem weight_sum (p : M) (y : Domain) :
    ∑ k : J,PartitionReferenceCoefficients.weight partition p k y=1 := by
  simpa only [PartitionReferenceCoefficients.weight,finsum_eq_sum_of_fintype]
    using (CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber)).sum_eq_one (mem_univ ((chartAt Domain p).symm y))

/-- Full ORIGINAL principal affine law, retaining the actual dK term. -/
theorem affine (i j : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frame G c i) (frame G c j) p) (a : Fin 4) :
    potential G c j p y a=PrincipalFrameCoordinates.potential (frameData G c) i j p y a+
      ClosedMatrixGroup.conjugate (PrincipalFrameCoordinates.coordinate (frameData G c) i j p y)
        (potential G c i p y a) := by
  have hyt := SmoothBundleFrame.source_target (frame G c i) (frame G c j) p hy
  have hxi := (SmoothBundleFrame.source_frames (frame G c i) (frame G c j) p hy).1
  have hii : y∈SmoothBundleFrame.source (frame G c i) (frame G c i) p :=
    ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target hyt,hxi,hxi⟩,
      (chartAt Domain p).right_inv hyt⟩
  have he (k : J) : PartitionReferenceCoefficients.weight partition p k y •
      PrincipalFrameCoordinates.potential (frameData G c) (label k) j p y a=
    PartitionReferenceCoefficients.weight partition p k y •
      (PrincipalFrameCoordinates.potential (frameData G c) i j p y a+
        ClosedMatrixGroup.conjugate (PrincipalFrameCoordinates.coordinate (frameData G c) i j p y)
          (PrincipalFrameCoordinates.potential (frameData G c) (label k) i p y a)) := by
    by_cases hk : PartitionReferenceCoefficients.weight partition p k y=0
    · simp only [hk,zero_smul,zero_mul,mul_zero,sub_self]
    · rw [PrincipalCocycleDifferential.potential_chain (frameData G c) (label k) i j p
        (weighted_source G c hii k hk) hy a]
  simp only [potential]
  simp_rw [he,smul_add]
  rw [Finset.sum_add_distrib,←Finset.sum_smul,weight_sum G c p y,one_smul]
  simp only [ClosedMatrixGroup.conjugate,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc]

end
end YangMillsUniqueness.Geometry.OriginalPrincipalReference
