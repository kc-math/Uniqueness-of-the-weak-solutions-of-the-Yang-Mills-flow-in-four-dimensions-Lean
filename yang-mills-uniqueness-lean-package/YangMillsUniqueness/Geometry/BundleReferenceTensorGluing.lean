import YangMillsUniqueness.Geometry.BundleReferenceTensorAgreement
import YangMillsUniqueness.Geometry.LocalTwoTensorMeasurable
import YangMillsUniqueness.Geometry.AESectionGluing
import YangMillsUniqueness.Geometry.GlobalBundleH1Classes

/-! A global actual bundle two-tensor representing the weak reference derivative.
It recovers every local D-Gamma+B^0 class, is measurable in the genuine
twice-iterated Hom total space, and is unique up to volume AE equality. -/

namespace YangMillsUniqueness.Geometry.BundleReferenceTensorGluing
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space BundleReferenceTensorAgreement
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]
  (hK : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).K (frames i).baseSet)
  (hcover : ∀ x : M, ∃ i : ι, x ∈ (patches i).region)

def glued (z : Space centers patches frames) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  AESectionGluing.glue (fun i => (patches i).region) hcover (localTensor centers patches frames hK z) x

theorem glued_ae (z : Space centers patches frames) (i : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      glued centers patches frames hK hcover z x = localTensor centers patches frames hK z i x :=
  AESectionGluing.glue_ae RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localTensor centers patches frames hK z)
    (pairwise_agreement centers patches frames hK z) i

theorem unique (z : Space centers patches frames)
    {B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x}
    (hB : ∀ i, ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      B x = localTensor centers patches frames hK z i x) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)), B x = glued centers patches frames hK hcover z x :=
  AESectionGluing.unique RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localTensor centers patches frames hK z) hB

theorem glued_aemeasurable
    [MeasurableSpace (LocalTwoTensorMeasurable.Total (rank := rank) (E := E))]
    [BorelSpace (LocalTwoTensorMeasurable.Total (rank := rank) (E := E))]
    (z : Space centers patches frames) :
    AEMeasurable (fun x => (⟨x, glued centers patches frames hK hcover z x⟩ :
      LocalTwoTensorMeasurable.Total (rank := rank) (E := E))) (RiemannianVolume.volume (M := M)) :=
  AESectionGluing.aemeasurable_glue RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localTensor centers patches frames hK z)
    (pairwise_agreement centers patches frames hK z)
    (fun x v => (⟨x, v⟩ : LocalTwoTensorMeasurable.Total (rank := rank) (E := E)))
    (fun i => LocalTwoTensorMeasurable.reference_aemeasurable (frames i) (centers i) (patches i) (hK i)
      (localValue centers patches frames i z))

theorem glued_coefficients (z : Space centers patches frames) (i : ι) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (glued centers patches frames hK hcover z) y a b =
        CompactReferenceWeakH1.covariant (frames i) (centers i) (patches i) (hK i)
          (localValue centers patches frames i z) y a b := by
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp
    (glued_ae centers patches frames hK hcover z i), ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  intro a b
  have h := congrArg (fun L => (frames i).continuousLinearMapAt ℝ _
    (L (frame (centers i) ((chartAt Domain (centers i)).symm y) a)
      (frame (centers i) ((chartAt Domain (centers i)).symm y) b))) he
  change BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (glued centers patches frames hK hcover z) y a b =
    BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (localTensor centers patches frames hK z i) y a b at h
  exact h.trans (LocalWeakReferenceTensor.coefficients_representative (frames i) (patches i) (hK i) _ hy a b)

abbrev TensorClasses := AESectionClass.Space (RiemannianVolume.volume (M := M))
  (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x)

def ofAtlas (z : Space centers patches frames) : TensorClasses (E := E) :=
  AESectionClass.mk _ _ (glued centers patches frames hK hcover z)

def derivative (a : GlobalBundleH1Classes.Space centers patches frames) : TensorClasses (E := E) :=
  ofAtlas centers patches frames hK hcover
    ((GlobalBundleH1Classes.atlasEquiv centers patches frames hcover
      (fun i _ hy => hK i ((patches i).patch_compact hy))).symm a)

theorem derivative_ofAtlas (z : Space centers patches frames) :
    derivative centers patches frames hK hcover
      (GlobalBundleH1Classes.ofAtlas centers patches frames hcover
        (fun i _ hy => hK i ((patches i).patch_compact hy)) z) =
      ofAtlas centers patches frames hK hcover z := by
  exact congrArg (ofAtlas centers patches frames hK hcover)
    ((GlobalBundleH1Classes.atlasEquiv centers patches frames hcover
      (fun i _ hy => hK i ((patches i).patch_compact hy))).symm_apply_apply z)

end
end YangMillsUniqueness.Geometry.BundleReferenceTensorGluing
