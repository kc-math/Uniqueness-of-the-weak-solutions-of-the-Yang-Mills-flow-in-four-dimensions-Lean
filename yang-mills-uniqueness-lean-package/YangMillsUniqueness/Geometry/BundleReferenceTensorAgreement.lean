import YangMillsUniqueness.Geometry.BundleOverlapWeakH1
import YangMillsUniqueness.Geometry.WeakReferenceTensorChartTransport
import YangMillsUniqueness.Geometry.BundleOverlapWindows
import YangMillsUniqueness.Geometry.AELocality

/-! Compatible weak atlas graphs give AE-compatible actual reference two-tensors.
The overlap argument uses actual C2 transport and equality of weak H1 graphs. -/

namespace YangMillsUniqueness.Geometry.BundleReferenceTensorAgreement
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]
  (hK : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).K (frames i).baseSet)

def localTensor (z : Space centers patches frames) (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  LocalWeakReferenceTensor.representative (frames i) (patches i) (hK i) (localValue centers patches frames i z) x

omit [MeasurableSpace M] [BorelSpace M] in
theorem window_agreement_coordinates (z : Space centers patches frames) (i j : ι)
    (o : Overlap centers patches frames i j) : ∀ᵐ y ∂domainMeasure o.U,
      localTensor centers patches frames hK z i ((chartAt Domain o.center).symm y) =
        localTensor centers patches frames hK z j ((chartAt Domain o.center).symm y) := by
  letI := o.frame_mem
  letI : IsFiniteMeasure (domainMeasure o.U) := o.leftWindow.source_finite
  have hl := WeakReferenceTensorChartTransport.representative_ae_coordinates (frames i) o.frame o.center (centers i)
    (patches i) (BundleOverlapWeakH1.leftWindow2 o) (BundleOverlapRegion.patch o).compact_target
    (fun _ hy => o.left_frame_domain (o.compact_left hy)) (hK i) o.left_image o.left_source o.left_agrees
    (localValue centers patches frames i z)
  have hr := WeakReferenceTensorChartTransport.representative_ae_coordinates (frames j) o.frame o.center (centers j)
    (patches j) (BundleOverlapWeakH1.rightWindow2 o) (BundleOverlapRegion.patch o).compact_target
    (fun _ hy => o.right_frame_domain (o.compact_right hy)) (hK j) o.right_image o.right_source o.right_agrees
    (localValue centers patches frames j z)
  have he := BundleOverlapWeakH1.compatibility o z
  filter_upwards [hl, hr] with y hl hr
  change LocalWeakReferenceTensor.representative o.frame (BundleOverlapRegion.patch o)
      (fun _ hy => (o.left_frame_domain (o.compact_left hy)).2)
      (BundleOverlapWeakH1.leftMap o (localValue centers patches frames i z)) ((chartAt Domain o.center).symm y) = _ at hl
  change LocalWeakReferenceTensor.representative o.frame (BundleOverlapRegion.patch o)
      (fun _ hy => (o.left_frame_domain (o.compact_left hy)).2)
      (BundleOverlapWeakH1.rightMap o (localValue centers patches frames j z)) ((chartAt Domain o.center).symm y) = _ at hr
  rw [he] at hl
  exact hl.symm.trans hr

variable [SecondCountableTopology M] [Nonempty M]

theorem window_agreement (z : Space centers patches frames) (i j : ι)
    (o : Overlap centers patches frames i j) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (BundleOverlapRegion.region o),
      localTensor centers patches frames hK z i x = localTensor centers patches frames hK z j x :=
  (RiemannianPatchAE.ae_iff (BundleOverlapRegion.patch o)).mpr
    (window_agreement_coordinates centers patches frames hK z i j o)

theorem pairwise_agreement (z : Space centers patches frames) (i j : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict ((patches i).region ∩ (patches j).region),
      localTensor centers patches frames hK z i x = localTensor centers patches frames hK z j x := by
  apply AELocality.of_open_neighborhoods
  intro x hx
  obtain ⟨o, ho⟩ := BundleOverlapWindows.exists_window centers patches frames
    (fun i _ hy => hK i ((patches i).patch_compact hy)) i j hx.1 hx.2
  exact ⟨BundleOverlapRegion.region o, BundleOverlapRegion.region_open o, ho,
    window_agreement centers patches frames hK z i j o⟩

end
end YangMillsUniqueness.Geometry.BundleReferenceTensorAgreement
