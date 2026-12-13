import YangMillsUniqueness.Geometry.BundleOverlapCoefficients
import YangMillsUniqueness.Geometry.BundleOverlapWindows
import YangMillsUniqueness.Geometry.RiemannianPatchAE
import YangMillsUniqueness.Geometry.AELocality

/-!
# Compatible Hilbert atlas data give AE-compatible actual bundle sections

Every comparison map is identified with actual common-frame
coefficients. Local windows exist around all overlap points; second
countability reduces them to countably many null sets. Thus the earlier
closed-kernel Hilbert atlas has genuine geometric compatibility.
-/

namespace YangMillsUniqueness.Geometry.BundleAtlasAEAgreement
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]

def localSection (z : Space centers patches frames) (i : ι) (x : M) : TangentSpace I x →L[ℝ] E x :=
  LocalBundleH1Space.representative (frames i) (patches i) (localValue centers patches frames i z) x

variable (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)

include hE in
omit [MeasurableSpace M] [BorelSpace M] in
theorem window_agreement_coordinates (z : Space centers patches frames) (i j : ι)
    (o : Overlap centers patches frames i j) : ∀ᵐ y ∂domainMeasure o.U,
      localSection centers patches frames z i ((chartAt Domain o.center).symm y) =
      localSection centers patches frames z j ((chartAt Domain o.center).symm y) := by
  letI := o.frame_mem
  have hl := BundleOverlapCoefficients.transport_representative_ae (frames i) o.frame o.center (centers i)
    (patches i) (hE i) o.leftWindow o.left_source o.left_agrees o.left_base o.left_frame_domain
    o.left_image (localValue centers patches frames i z)
  have hr := BundleOverlapCoefficients.transport_representative_ae (frames j) o.frame o.center (centers j)
    (patches j) (hE j) o.rightWindow o.right_source o.right_agrees o.right_base o.right_frame_domain
    o.right_image (localValue centers patches frames j z)
  filter_upwards [hl, hr, ae_restrict_mem o.open_patch.measurableSet] with y hl hr hy
  apply BundleOverlapCoefficients.coefficients_injective o.frame o.center _ _
    ((BundleOverlapRegion.patch o).patch_target hy) (o.left_frame_domain (o.compact_left (o.patch_compact hy))).2
  intro a
  calc
    _ = o.leftMap (localValue centers patches frames i z) y a := (hl a).symm
    _ = o.rightMap (localValue centers patches frames j z) y a := by
      rw [BundleAtlasH1Space.overlap centers patches frames z i j o]
    _ = _ := hr a

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

include hE in
theorem window_agreement (z : Space centers patches frames) (i j : ι)
    (o : Overlap centers patches frames i j) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (BundleOverlapRegion.region o),
      localSection centers patches frames z i x = localSection centers patches frames z j x :=
  (RiemannianPatchAE.ae_iff (BundleOverlapRegion.patch o)).mpr
    (window_agreement_coordinates centers patches frames hE z i j o)

include hE in
theorem pairwise_agreement (z : Space centers patches frames) (i j : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict ((patches i).region ∩ (patches j).region),
      localSection centers patches frames z i x = localSection centers patches frames z j x := by
  apply AELocality.of_open_neighborhoods
  intro x hx
  obtain ⟨o, ho⟩ := BundleOverlapWindows.exists_window centers patches frames hE i j hx.1 hx.2
  exact ⟨BundleOverlapRegion.region o, BundleOverlapRegion.region_open o, ho,
    window_agreement centers patches frames hE z i j o⟩

end
end YangMillsUniqueness.Geometry.BundleAtlasAEAgreement
