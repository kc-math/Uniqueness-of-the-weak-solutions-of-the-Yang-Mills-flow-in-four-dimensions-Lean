import YangMillsUniqueness.Geometry.SpatialAtlasH1Independence
import YangMillsUniqueness.Geometry.CompactBundleH1Space
import YangMillsUniqueness.Spatial.CompactCriticalLocality

/-! Global bundle H1 fields have genuine critical L4 coordinate values
on every relatively compact chart/frame window. Actual small-ball
transport and compact locality establish this even for arbitrary target
patch boundaries. No independent L4 membership is assumed. -/

namespace YangMillsUniqueness.Geometry.BundleH1CriticalLocality
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasReconstruction
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]
  (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)
  (hcover : ∀ x : M, ∃ i : ι, x∈(patches i).region)

include hE hcover in
theorem array_memLp_four (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
    [MemTrivializationAtlas f] (p : M) (s : Patch p)
    (hK : MapsTo (chartAt Domain p).symm s.K f.baseSet)
    (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) (hA : HasLocalH1 centers patches frames A) :
    MemLp (BundleSpatialH1Locality.array f p A) 4 (domainMeasure s.U) := by
  apply CompactCriticalLocality.oneForm_memLp_four_of_local_balls s.compact s.open_patch s.patch_compact
  intro y hy
  obtain ⟨i,hi⟩ := hcover ((chartAt Domain p).symm y)
  obtain ⟨z,hz⟩ := hA i
  exact BundleSpatialH1Locality.local_ball_from_patch f p A (frames i) (centers i) (patches i)
    (hE i) z hz (s.compact_target hy) hi (hK hy)

section Compact
variable [CompactSpace M]

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)

theorem atlas_local_memLp_four (z : CompactBundleH1Space.Atlas (rank := rank) (E := E))
    (i : Index (rank := rank) (E := E)) :
    MemLp (OneFormH1Space.value (CompactBundleCover.patches i).U
      (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches
        CompactBundleCover.frames i z)) 4 (domainMeasure (CompactBundleCover.patches i).U) := by
  let A := BundleAtlasGluing.glued CompactBundleCover.centers CompactBundleCover.patches
    CompactBundleCover.frames CompactBundleCover.covers z
  have hA := BundleAtlasReconstruction.hasLocalH1_glued CompactBundleCover.centers
    CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.frame_domain
    CompactBundleCover.covers z
  have h := array_memLp_four CompactBundleCover.centers CompactBundleCover.patches
    CompactBundleCover.frames CompactBundleCover.frame_domain CompactBundleCover.covers
    (CompactBundleCover.frames i) (CompactBundleCover.centers i) (CompactBundleCover.patches i)
    (CompactBundleCover.pointPatch_frame i.val) A hA
  have he : BundleSpatialH1Locality.array (CompactBundleCover.frames i) (CompactBundleCover.centers i) A
      =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      OneFormH1Space.value (CompactBundleCover.patches i).U
        (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches
          CompactBundleCover.frames i z) := by
    filter_upwards [BundleAtlasGluing.glued_coefficients CompactBundleCover.centers CompactBundleCover.patches
      CompactBundleCover.frames CompactBundleCover.covers CompactBundleCover.frame_domain z i] with y hy
    exact PiLp.ext hy
  exact (memLp_congr_ae he).mp h

theorem global_coordinate_memLp_four (z : CompactBundleH1Space.Space (rank := rank) (E := E))
    (i : Index (rank := rank) (E := E)) :
    MemLp (BundleSpatialH1Locality.array (CompactBundleCover.frames i) (CompactBundleCover.centers i)
      (CompactBundleH1Space.representative z)) 4 (domainMeasure (CompactBundleCover.patches i).U) :=
  array_memLp_four CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames
    CompactBundleCover.frame_domain CompactBundleCover.covers (CompactBundleCover.frames i)
    (CompactBundleCover.centers i) (CompactBundleCover.patches i) (CompactBundleCover.pointPatch_frame i.val)
    (CompactBundleH1Space.representative z) (CompactBundleH1Space.representative_localH1 z)

end Compact
end
end YangMillsUniqueness.Geometry.BundleH1CriticalLocality
