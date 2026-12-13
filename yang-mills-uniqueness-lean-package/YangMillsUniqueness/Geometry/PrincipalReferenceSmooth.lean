import YangMillsUniqueness.Geometry.PrincipalReferenceAffine

/-! The constructed principal reference potentials are genuinely smooth
across support boundaries of the partition, in every actual spatial chart. -/

namespace YangMillsUniqueness.Geometry.PrincipalReferenceSmooth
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
  (j : ι) (p : M)

include hρ in
omit [Fintype ι] in
theorem term (k : ι) (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y => PartitionReferenceCoefficients.weight ρ p k y • PrincipalFrameCoordinates.potential d k j p y i)
    (SmoothBundleFrame.source (frames j) (frames j) p) := by
  intro y hy
  have hyt := SmoothBundleFrame.source_target (frames j) (frames j) p hy
  have hxj := (SmoothBundleFrame.source_frames (frames j) (frames j) p hy).1
  by_cases hs : (chartAt Domain p).symm y ∈ tsupport (ρ k)
  · have hkj : y ∈ SmoothBundleFrame.source (frames k) (frames j) p :=
      ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target hyt,hρ k hs,hxj⟩,(chartAt Domain p).right_inv hyt⟩
    exact (((PartitionReferenceCoefficients.weight_smooth ρ p k).contDiffAt
      ((chartAt Domain p).open_target.mem_nhds hyt)).smul
      ((PrincipalFrameCoordinates.potential_smooth d k j p i).contDiffAt
        ((SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hkj))).contDiffWithinAt
  · have he : (fun z => PartitionReferenceCoefficients.weight ρ p k z • PrincipalFrameCoordinates.potential d k j p z i)
        =ᶠ[𝓝 y] fun _ => 0 := by
      have hn := ((chartAt Domain p).symm.continuousAt hyt).preimage_mem_nhds
        ((isClosed_tsupport (ρ k)).isOpen_compl.mem_nhds hs)
      filter_upwards [hn] with z hz
      simp only [PartitionReferenceCoefficients.weight,image_eq_zero_of_notMem_tsupport hz,zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

include hρ in
theorem potential (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y => PrincipalReferenceCoefficients.potential d ρ j p y i)
    (SmoothBundleFrame.source (frames j) (frames j) p) :=
  ContDiffOn.sum (fun k _ => term d ρ hρ j p k i)

end
end YangMillsUniqueness.Geometry.PrincipalReferenceSmooth
