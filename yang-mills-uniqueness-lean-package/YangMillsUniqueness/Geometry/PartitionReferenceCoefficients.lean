import YangMillsUniqueness.Geometry.BundleFlatReferenceChart
import YangMillsUniqueness.Geometry.PartitionReferenceDerivative

/-!
# Local coefficients of the constructed partition reference connection

Each contribution is the genuine flat-reference coefficient times its
actual partition weight. At a point outside the weight's closed support
it vanishes on a neighborhood; on its support both frames are valid.
This proves continuity across the frame-domain boundaries. The smooth
coordinate identity is derived from the actual global finite sum.
-/

namespace YangMillsUniqueness.Geometry.PartitionReferenceCoefficients
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} [Fintype ι]
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ k, MemTrivializationAtlas (frames k)]
  (ρ : SmoothPartitionOfUnity ι I M univ)
  (hρ : ρ.IsSubordinate (fun k => (frames k).baseSet))
  (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f] (p : M)

def weight (k : ι) (y : Domain) : ℝ := ρ k ((chartAt Domain p).symm y)
def coefficients (y : Domain) (i : Fin 4) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  ∑ k : ι, weight ρ p k y • LocalFrameReferenceH1.coefficients (frames k) f p y i

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  [∀ x, NormedAddCommGroup (E x)] [FiberBundle (MatrixFiber rank) E]
  [∀ k, MemTrivializationAtlas (frames k)] [MemTrivializationAtlas f] [Fintype ι] in
theorem weight_smooth (k : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (weight ρ p k) (chartAt Domain p).target := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (ρ k).contMDiff.comp_contMDiffOn contMDiffOn_chart_symm

include hρ in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] [Fintype ι] in
theorem term_continuousOn (k : ι) (i : Fin 4) :
    ContinuousOn (fun y => weight ρ p k y • LocalFrameReferenceH1.coefficients (frames k) f p y i)
      (SmoothBundleFrame.source f f p) := by
  intro y hy
  have hyt := SmoothBundleFrame.source_target f f p hy
  have hxf := (SmoothBundleFrame.source_frames f f p hy).1
  have hw : ContinuousAt (weight ρ p k) y :=
    ((weight_smooth ρ p k).contDiffAt ((chartAt Domain p).open_target.mem_nhds hyt)).continuousAt
  by_cases hs : (chartAt Domain p).symm y ∈ tsupport (ρ k)
  · have hys : y ∈ SmoothBundleFrame.source (frames k) f p :=
      ⟨(chartAt Domain p).symm y, ⟨(chartAt Domain p).map_target hyt, hρ k hs, hxf⟩,
        (chartAt Domain p).right_inv hyt⟩
    have hB : ContinuousAt (fun z => LocalFrameReferenceH1.coefficients (frames k) f p z i) y :=
      (continuous_apply i).continuousAt.comp
        ((LocalFrameReferenceH1.coefficients_continuousOn (frames k) f p).continuousAt
          ((SmoothBundleFrame.source_open (frames k) f p).mem_nhds hys))
    exact (hw.smul hB).continuousWithinAt
  · have he : (fun z => weight ρ p k z • LocalFrameReferenceH1.coefficients (frames k) f p z i) =ᶠ[𝓝 y]
        fun _ => 0 := by
      have hn := ((chartAt Domain p).symm.continuousAt hyt).preimage_mem_nhds
        ((isClosed_tsupport (ρ k)).isOpen_compl.mem_nhds hs)
      filter_upwards [hn] with z hz
      simp only [weight, image_eq_zero_of_notMem_tsupport hz, zero_smul]
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt

include hρ in
omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem coefficients_continuousOn : ContinuousOn (coefficients frames ρ f p) (SmoothBundleFrame.source f f p) :=
  continuousOn_pi.mpr fun i => continuousOn_finsetSum _ (fun k _ => term_continuousOn frames ρ hρ f p k i)

include hρ in
theorem derivative_coordinates {s : ∀ x, E x} (hs : BundleFlatDerivative.Smooth (rank := rank) s)
    {y : Domain} (hy : y ∈ SmoothBundleFrame.source f f p) (i : Fin 4) :
    f.continuousLinearMapAt ℝ ((chartAt Domain p).symm y)
      (PartitionReferenceDerivative.derivative frames ρ s ((chartAt Domain p).symm y)
        (frame p ((chartAt Domain p).symm y) i)) =
      fderiv ℝ (fun z => BundleFlatDerivative.coordinates f s ((chartAt Domain p).symm z)) y
        (EuclideanSpace.single i 1) +
      coefficients frames ρ f p y i (BundleFlatDerivative.coordinates f s ((chartAt Domain p).symm y)) := by
  let x := (chartAt Domain p).symm y
  have hyt := SmoothBundleFrame.source_target f f p hy
  have hxf := (SmoothBundleFrame.source_frames f f p hy).1
  have he (k : ι) : weight ρ p k y •
      f.continuousLinearMapAt ℝ x (BundleFlatDerivative.flat (frames k) s x (frame p x i)) =
      weight ρ p k y • (fderiv ℝ (fun z => BundleFlatDerivative.coordinates f s ((chartAt Domain p).symm z)) y
        (EuclideanSpace.single i 1) +
        LocalFrameReferenceH1.coefficients (frames k) f p y i (BundleFlatDerivative.coordinates f s x)) := by
    by_cases hk : weight ρ p k y = 0
    · simp only [hk, zero_smul]
    · have hxe := hρ k (subset_tsupport (ρ k) hk)
      exact congrArg (fun v : MatrixFiber rank => weight ρ p k y • v)
        (BundleFlatReferenceChart.flat_coordinate (frames k) f p hs
          ⟨x, ⟨(chartAt Domain p).map_target hyt, hxe, hxf⟩, (chartAt Domain p).right_inv hyt⟩ i)
  have hsum : ∑ k : ι, weight ρ p k y = 1 := by
    simpa only [weight, finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  rw [PartitionReferenceDerivative.apply, map_sum]
  simp only [map_smul]
  change (∑ k : ι, weight ρ p k y • f.continuousLinearMapAt ℝ x (BundleFlatDerivative.flat (frames k) s x (frame p x i))) = _
  simp_rw [he, smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul]
  congr 1
  simp only [coefficients, sum_apply, smul_apply]
  rfl

end
end YangMillsUniqueness.Geometry.PartitionReferenceCoefficients
