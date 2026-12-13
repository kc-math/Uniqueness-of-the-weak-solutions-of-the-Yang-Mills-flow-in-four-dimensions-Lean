import YangMillsUniqueness.Geometry.BundleAtlasAEAgreement
import YangMillsUniqueness.Geometry.LocalBundleMeasurable
import YangMillsUniqueness.Geometry.AESectionGluing

/-!
# Global measurable bundle one-forms from the complete H1 atlas

Compatibility is proved by the preceding geometric overlap theorem.
The glued section is measurable in the actual Hom total space, recovers
every local L2 coefficient and weak derivative, and is unique AE.
Its AE class determines the entire H1 atlas element.
-/

namespace YangMillsUniqueness.Geometry.BundleAtlasGluing
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space BundleAtlasAEAgreement
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]
  (hcover : ∀ x : M, ∃ i : ι, x ∈ (patches i).region)

def glued (z : Space centers patches frames) (x : M) : TangentSpace I x →L[ℝ] E x :=
  AESectionGluing.glue (fun i => (patches i).region) hcover (localSection centers patches frames z) x

variable (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)

include hE in
theorem glued_ae (z : Space centers patches frames) (i : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      glued centers patches frames hcover z x = localSection centers patches frames z i x :=
  AESectionGluing.glue_ae RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localSection centers patches frames z)
    (pairwise_agreement centers patches frames hE z) i

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem unique (z : Space centers patches frames) {A : ∀ x : M, TangentSpace I x →L[ℝ] E x}
    (hA : ∀ i, ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      A x = localSection centers patches frames z i x) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)), A x = glued centers patches frames hcover z x :=
  AESectionGluing.unique RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localSection centers patches frames z) hA

include hE in
theorem glued_aemeasurable
    [MeasurableSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]
    [BorelSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]
    (z : Space centers patches frames) :
    AEMeasurable (fun x => (⟨x, glued centers patches frames hcover z x⟩ : LocalBundleMeasurable.Total (rank := rank) (E := E)))
      (RiemannianVolume.volume (M := M)) :=
  AESectionGluing.aemeasurable_glue RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localSection centers patches frames z)
    (pairwise_agreement centers patches frames hE z)
    (fun x v => (⟨x, v⟩ : LocalBundleMeasurable.Total (rank := rank) (E := E)))
    (fun i => LocalBundleMeasurable.representative_aemeasurable (frames i) (centers i) (patches i) (hE i)
      (localValue centers patches frames i z))

include hE in
theorem glued_coefficients (z : Space centers patches frames) (i : ι) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a : Fin 4,
      BundleOneFormCoordinates.coefficients (frames i) (centers i) (glued centers patches frames hcover z) y a =
        OneFormH1Space.value (patches i).U (localValue centers patches frames i z) y a := by
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp
    (glued_ae centers patches frames hcover hE z i), ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  intro a
  have h := congrArg (fun L => (frames i).continuousLinearMapAt ℝ _
    (L (frame (centers i) ((chartAt Domain (centers i)).symm y) a))) he
  change BundleOneFormCoordinates.coefficients (frames i) (centers i) (glued centers patches frames hcover z) y a =
    BundleOneFormCoordinates.coefficients (frames i) (centers i) (localSection centers patches frames z i) y a at h
  exact h.trans (LocalBundleH1Space.coefficients_representative (frames i) (patches i) (hE i) _ hy a)

include hE in
theorem glued_weakGradient (z : Space centers patches frames) (i : ι) (a : Fin 4) :
    WeakGradient (patches i).U
      (fun y => BundleOneFormCoordinates.coefficients (frames i) (centers i) (glued centers patches frames hcover z) y a)
      (OneFormH1Space.row (patches i).U a (OneFormH1Space.derivative (patches i).U (localValue centers patches frames i z))) := by
  apply SmoothWeakGradient.weakGradient_congr
    (OneFormH1Space.weakGradient (patches i).U (localValue centers patches frames i z) a) _ (EventuallyEq.refl _ _)
  filter_upwards [WeakSobolevClosed.coefficientProjection_ae (patches i).U a
    (OneFormH1Space.value (patches i).U (localValue centers patches frames i z)),
    glued_coefficients centers patches frames hcover hE z i] with y hp hc
  rw [hp, hc a]

include hE in
theorem glued_ae_injective {z w : Space centers patches frames}
    (h : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      glued centers patches frames hcover z x = glued centers patches frames hcover w x) : z = w := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  change localValue centers patches frames i z = localValue centers patches frames i w
  apply LocalBundleH1Space.representative_ae_injective (frames i) (patches i) (hE i)
  have hi : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      localSection centers patches frames z i x = localSection centers patches frames w i x := by
    filter_upwards [glued_ae centers patches frames hcover hE z i, ae_restrict_of_ae h,
      glued_ae centers patches frames hcover hE w i] with x hz he hw
    exact hz.symm.trans (he.trans hw)
  exact (RiemannianPatchAE.ae_iff (patches i)).mp hi

end
end YangMillsUniqueness.Geometry.BundleAtlasGluing
