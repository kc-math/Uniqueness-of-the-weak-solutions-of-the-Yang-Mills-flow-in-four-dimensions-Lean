import YangMillsUniqueness.Geometry.BundleFrameMetric
import YangMillsUniqueness.Geometry.ManifoldBilinearDerivative
import YangMillsUniqueness.Geometry.PartitionReferenceDerivative

/-! The actual flat and partition reference derivatives preserve the
metric derived from genuine orthogonal bundle transitions. -/

namespace YangMillsUniqueness.Geometry.FrameReferenceMetricCompatibility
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
  {ι : Type*} (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]
  (hcover : ∀ x : M, ∃ i, x ∈ (frames i).baseSet)
  (horth : BundleFrameMetric.OrthogonalChanges frames)

include horth in
omit [IsManifold I (⊤ : ℕ∞) M] in
theorem flat_compatible (i : ι) {s t : ∀ x, E x}
    (hs : BundleFlatDerivative.Smooth (rank := rank) s) (ht : BundleFlatDerivative.Smooth (rank := rank) t)
    {x : M} (hx : x ∈ (frames i).baseSet) (v : TangentSpace I x) :
    ManifoldVectorDerivative.derivative (fun y => BundleFrameMetric.form frames hcover y (s y) (t y)) x v =
      BundleFrameMetric.form frames hcover x (BundleFlatDerivative.flat (frames i) s x v) (t x) +
        BundleFrameMetric.form frames hcover x (s x) (BundleFlatDerivative.flat (frames i) t x v) := by
  have he : (fun y => BundleFrameMetric.form frames hcover y (s y) (t y)) =ᶠ[𝓝 x]
      (fun y => inner ℝ (BundleFlatDerivative.coordinates (frames i) s y)
        (BundleFlatDerivative.coordinates (frames i) t y)) := by
    filter_upwards [(frames i).open_baseSet.mem_nhds hx] with y hy
    exact BundleFrameMetric.form_in_frame frames hcover horth i hy _ _
  have hd := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) (he.mfderiv_eq (I := I) (I' := 𝓘(ℝ)))
  change ManifoldVectorDerivative.derivative _ x v = ManifoldVectorDerivative.derivative _ x v at hd
  rw [hd, BundleFrameMetric.form_in_frame frames hcover horth i hx,
    BundleFrameMetric.form_in_frame frames hcover horth i hx]
  simp only [BundleFlatDerivative.flat, ContinuousLinearMap.comp_apply,
    (frames i).continuousLinearMapAt_symmL hx]
  exact ManifoldBilinearDerivative.apply (innerSL ℝ)
    ((BundleFlatDerivative.coordinates_smoothAt (frames i) hs hx).mdifferentiableAt (by simp))
    ((BundleFlatDerivative.coordinates_smoothAt (frames i) ht hx).mdifferentiableAt (by simp)) v

variable [Fintype ι] (ρ : SmoothPartitionOfUnity ι I M univ)
  (hρ : ρ.IsSubordinate (fun i => (frames i).baseSet))

include horth hρ in
omit [IsManifold I (⊤ : ℕ∞) M] in
theorem partition_compatible {s t : ∀ x, E x}
    (hs : BundleFlatDerivative.Smooth (rank := rank) s) (ht : BundleFlatDerivative.Smooth (rank := rank) t)
    (x : M) (v : TangentSpace I x) :
    ManifoldVectorDerivative.derivative (fun y => BundleFrameMetric.form frames hcover y (s y) (t y)) x v =
      BundleFrameMetric.form frames hcover x (PartitionReferenceDerivative.derivative frames ρ s x v) (t x) +
        BundleFrameMetric.form frames hcover x (s x) (PartitionReferenceDerivative.derivative frames ρ t x v) := by
  let d := ManifoldVectorDerivative.derivative (fun y => BundleFrameMetric.form frames hcover y (s y) (t y)) x v
  have hsum : ∑ i : ι, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have he (i : ι) : ρ i x * d = ρ i x *
      (BundleFrameMetric.form frames hcover x (BundleFlatDerivative.flat (frames i) s x v) (t x) +
        BundleFrameMetric.form frames hcover x (s x) (BundleFlatDerivative.flat (frames i) t x v)) := by
    by_cases hi : ρ i x = 0
    · simp only [hi, zero_mul]
    · exact congrArg (fun r : ℝ => ρ i x * r)
        (flat_compatible frames hcover horth i hs ht (hρ i (subset_tsupport _ hi)) v)
  calc
    _ = ∑ i : ι, ρ i x * d := by rw [← Finset.sum_mul, hsum, one_mul]
    _ = _ := by
      simp_rw [he]
      rw [PartitionReferenceDerivative.apply, PartitionReferenceDerivative.apply]
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        smul_eq_mul, mul_add, Finset.sum_add_distrib]

end
end YangMillsUniqueness.Geometry.FrameReferenceMetricCompatibility
