import YangMillsUniqueness.Geometry.BundleAtlasL2Space

/-!
# Genuine measurable global sections of the complete L2 bundle atlas

Actual L2 chart/frame compatibility gives local-section agreement on
every overlap. The global section is glued in the original bundle and
recovers every L2 coordinate class. No weak spatial derivative is
assumed for these sections.
-/

namespace YangMillsUniqueness.Geometry.BundleAtlasL2Gluing
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance (n : ℕ) : MeasurableSpace (CoefficientFiber n) := borel _
local instance (n : ℕ) : BorelSpace (CoefficientFiber n) := ⟨rfl⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]

theorem transport_lift_ae
    (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
    [MemTrivializationAtlas e] [MemTrivializationAtlas f]
    (p q : M) (s : Patch q) (hE : MapsTo (chartAt Domain q).symm s.U e.baseSet)
    (w : NonlinearChartMeasure.Window) (hS : w.chart.source ⊆ (transition p q).source)
    (hA : EqOn w.chart (transition p q) w.chart.source)
    (hb : ContinuousOn (chartAt Domain p).symm w.chart.source)
    (hB : MapsTo (chartAt Domain p).symm w.chart.source (e.baseSet ∩ f.baseSet))
    (himage : w.chart '' w.U ⊆ s.U) (z : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    ∀ᵐ y ∂domainMeasure w.U, ∀ i : Fin 4,
      BundleFrameLpTransport.transport e f w (chartAt Domain p).symm hb hB
        (Measure.restrict_mono himage le_rfl) z y i=
      BundleOneFormCoordinates.coefficients f p
        (BundleOneFormCoordinates.lift e q (fun y j => z y j)) y i := by
  filter_upwards [BundleFrameLpTransport.transport_ae e f w (chartAt Domain p).symm hb hB
    (Measure.restrict_mono himage le_rfl) z,ae_restrict_mem w.open_patch.measurableSet] with y ht hy
  have hs := w.patch_source hy
  have heq : (w.chart : Domain → Domain) =ᶠ[𝓝 y] transition p q :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hs) fun _ hz => hA hz
  have hi : transition p q y ∈ s.U := by
    rw [← hA hs]
    exact himage (mem_image_of_mem _ hy)
  intro i
  rw [ht,BundleFrameLpTransport.field,BundleFrameLpTransport.actionL_apply,
    NonlinearChartDifferential.action_apply,NonlinearChartMeasure.point_eq _ hs,hA hs,heq.fderiv_eq,
    BundleOneFormTransition.coefficients_chart e f p q _ (hS hs) (hB hs) i]
  have hc (j : Fin 4) : BundleOneFormCoordinates.coefficients e q
      (BundleOneFormCoordinates.lift e q (fun y k => z y k)) (transition p q y) j=z (transition p q y) j :=
    BundleOneFormCoordinates.coefficients_lift e q _ (s.patch_target hi) (hE hi) j
  simp only [hc]
  rfl

variable {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]

def localSection (z : BundleAtlasL2Space.Space centers patches frames) (i : ι) (x : M) : TangentSpace I x →L[ℝ] E x :=
  BundleOneFormCoordinates.lift (frames i) (centers i)
    (fun y j => BundleAtlasL2Space.localValue centers patches frames i z y j) x

variable (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)

include hE in
theorem window_agreement_coordinates (z : BundleAtlasL2Space.Space centers patches frames) (i j : ι)
    (o : BundleAtlasH1Space.Overlap centers patches frames i j) :
    ∀ᵐ y ∂domainMeasure o.U,
      localSection centers patches frames z i ((chartAt Domain o.center).symm y)=
        localSection centers patches frames z j ((chartAt Domain o.center).symm y) := by
  letI := o.frame_mem
  have hl := transport_lift_ae (frames i) o.frame o.center (centers i) (patches i) (hE i)
    o.leftWindow o.left_source o.left_agrees o.left_base o.left_frame_domain o.left_image
    (BundleAtlasL2Space.localValue centers patches frames i z)
  have hr := transport_lift_ae (frames j) o.frame o.center (centers j) (patches j) (hE j)
    o.rightWindow o.right_source o.right_agrees o.right_base o.right_frame_domain o.right_image
    (BundleAtlasL2Space.localValue centers patches frames j z)
  filter_upwards [hl,hr,ae_restrict_mem o.open_patch.measurableSet] with y hl hr hy
  apply BundleOverlapCoefficients.coefficients_injective o.frame o.center _ _
    ((BundleOverlapRegion.patch o).patch_target hy) (o.left_frame_domain (o.compact_left (o.patch_compact hy))).2
  intro k
  calc
    _ = BundleAtlasL2Space.leftMap centers patches frames ⟨i,j,o⟩
        (BundleAtlasL2Space.localValue centers patches frames i z) y k := (hl k).symm
    _ = BundleAtlasL2Space.rightMap centers patches frames ⟨i,j,o⟩
        (BundleAtlasL2Space.localValue centers patches frames j z) y k := by
      rw [BundleAtlasL2Space.overlap centers patches frames z ⟨i,j,o⟩]
    _ = _ := hr k

variable [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

include hE in
theorem pairwise_agreement (z : BundleAtlasL2Space.Space centers patches frames) (i j : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict ((patches i).region ∩ (patches j).region),
      localSection centers patches frames z i x=localSection centers patches frames z j x := by
  apply AELocality.of_open_neighborhoods
  intro x hx
  obtain ⟨o,ho⟩ := BundleOverlapWindows.exists_window centers patches frames hE i j hx.1 hx.2
  exact ⟨BundleOverlapRegion.region o,BundleOverlapRegion.region_open o,ho,
    (RiemannianPatchAE.ae_iff (BundleOverlapRegion.patch o)).mpr
      (window_agreement_coordinates centers patches frames hE z i j o)⟩

variable (hcover : ∀ x : M, ∃ i : ι, x ∈ (patches i).region)

def glued (z : BundleAtlasL2Space.Space centers patches frames) (x : M) : TangentSpace I x →L[ℝ] E x :=
  AESectionGluing.glue (fun i => (patches i).region) hcover (localSection centers patches frames z) x

include hE in
theorem glued_ae (z : BundleAtlasL2Space.Space centers patches frames) (i : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      glued centers patches frames hcover z x=localSection centers patches frames z i x :=
  AESectionGluing.glue_ae RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localSection centers patches frames z)
    (pairwise_agreement centers patches frames hE z) i

include hE in
theorem glued_coefficients (z : BundleAtlasL2Space.Space centers patches frames) (i : ι) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j : Fin 4,
      BundleOneFormCoordinates.coefficients (frames i) (centers i) (glued centers patches frames hcover z) y j=
        BundleAtlasL2Space.localValue centers patches frames i z y j := by
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp (glued_ae centers patches frames hE hcover z i),
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  intro j
  have h := congrArg (fun L => (frames i).continuousLinearMapAt ℝ _
    (L (frame (centers i) ((chartAt Domain (centers i)).symm y) j))) he
  exact h.trans (BundleOneFormCoordinates.coefficients_lift (frames i) (centers i) _
    ((patches i).patch_target hy) (hE i hy) j)

include hE in
theorem glued_ae_injective {z w : BundleAtlasL2Space.Space centers patches frames}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, glued centers patches frames hcover z x=
      glued centers patches frames hcover w x) : z=w := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [glued_coefficients centers patches frames hE hcover z i,
    glued_coefficients centers patches frames hE hcover w i,
    (RiemannianPatchAE.ae_iff (patches i)).mp (ae_restrict_of_ae he)] with y hz hw he
  apply PiLp.ext
  intro j
  change BundleAtlasL2Space.localValue centers patches frames i z y j=
    BundleAtlasL2Space.localValue centers patches frames i w y j
  rw [← hz j,← hw j]
  dsimp only [BundleOneFormCoordinates.coefficients]
  rw [he]

include hE in
theorem glued_aemeasurable
    [MeasurableSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]
    [BorelSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]
    (z : BundleAtlasL2Space.Space centers patches frames) :
    AEMeasurable (fun x => (⟨x,glued centers patches frames hcover z x⟩ : LocalBundleMeasurable.Total (rank := rank) (E := E)))
      RiemannianVolume.volume :=
  AESectionGluing.aemeasurable_glue RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localSection centers patches frames z)
    (pairwise_agreement centers patches frames hE z)
    (fun x v => (⟨x,v⟩ : LocalBundleMeasurable.Total (rank := rank) (E := E)))
    (fun i => LocalBundleMeasurable.lift_aemeasurable (frames i) (centers i) (patches i) (hE i)
      (Lp.aestronglyMeasurable (BundleAtlasL2Space.localValue centers patches frames i z)).aemeasurable)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem glued_coefficient (z : BundleAtlasH1Space.Space centers patches frames) :
    glued centers patches frames hcover (BundleAtlasL2Space.coefficient centers patches frames z)=
      BundleAtlasGluing.glued centers patches frames hcover z := rfl

end
end YangMillsUniqueness.Geometry.BundleAtlasL2Gluing
