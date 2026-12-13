import YangMillsUniqueness.Geometry.AESectionClass
import YangMillsUniqueness.Geometry.BundleAtlasReconstruction
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Actual global H1 section classes and their complete graph metric

The underlying objects are AE classes of genuine bundle sections with
local weak H1 representatives. The complete Hilbert atlas is proved
bijective to these classes. Its graph metric makes the classes complete;
this does not assert equality of norms from different atlases.
-/

namespace YangMillsUniqueness.Geometry.GlobalBundleH1Classes
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space BundleAtlasReconstruction
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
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

abbrev Classes := AESectionClass.Space (RiemannianVolume.volume (M := M)) (fun x : M => TangentSpace I x →L[ℝ] E x)
abbrev rep (a : Classes (E := E)) := AESectionClass.representative _ _ a
def Space := {a : Classes (E := E) // HasLocalH1 centers patches frames (rep a)}

variable (hcover : ∀ x : M, ∃ i : ι, x ∈ (patches i).region)
  (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)

def ofAtlas (z : BundleAtlasH1Space.Space centers patches frames) : Space centers patches frames :=
  ⟨AESectionClass.mk _ _ (BundleAtlasGluing.glued centers patches frames hcover z),
    hasLocalH1_congr centers patches frames
      (Filter.Eventually.mono (AESectionClass.representative_mk (RiemannianVolume.volume (M := M)) _
        (BundleAtlasGluing.glued centers patches frames hcover z)) fun _ hx => hx.symm)
      (hasLocalH1_glued centers patches frames hE hcover z)⟩

include hE in
theorem ofAtlas_injective : Function.Injective (ofAtlas centers patches frames hcover hE) := by
  intro z w h
  exact BundleAtlasGluing.glued_ae_injective centers patches frames hcover hE
    (Quotient.exact (congrArg Subtype.val h))

include hE in
theorem ofAtlas_surjective : Function.Surjective (ofAtlas centers patches frames hcover hE) := by
  intro a
  obtain ⟨z, hz, _⟩ := exists_unique centers patches frames hE hcover (rep a.val) a.property
  refine ⟨z, Subtype.ext ?_⟩
  change AESectionClass.mk _ _ (BundleAtlasGluing.glued centers patches frames hcover z) = a.val
  rw [← AESectionClass.mk_representative _ _ a.val]
  exact Quotient.sound (Filter.Eventually.mono hz fun _ hx => hx.symm)

def atlasEquiv : BundleAtlasH1Space.Space centers patches frames ≃ Space centers patches frames :=
  Equiv.ofBijective (ofAtlas centers patches frames hcover hE)
    ⟨ofAtlas_injective centers patches frames hcover hE, ofAtlas_surjective centers patches frames hcover hE⟩

@[implicit_reducible] def graphMetric : MetricSpace (Space centers patches frames) :=
  MetricSpace.induced (atlasEquiv centers patches frames hcover hE).symm
    (atlasEquiv centers patches frames hcover hE).symm.injective inferInstance

def atlasIsometry :
    letI := graphMetric centers patches frames hcover hE
    BundleAtlasH1Space.Space centers patches frames ≃ᵢ Space centers patches frames := by
  letI := graphMetric centers patches frames hcover hE
  exact { atlasEquiv centers patches frames hcover hE with
    isometry_toFun := by
      intro z w
      change edist ((atlasEquiv centers patches frames hcover hE).symm
        ((atlasEquiv centers patches frames hcover hE) z))
        ((atlasEquiv centers patches frames hcover hE).symm
        ((atlasEquiv centers patches frames hcover hE) w)) = edist z w
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] }

theorem complete :
    letI := graphMetric centers patches frames hcover hE
    CompleteSpace (Space centers patches frames) := by
  letI := graphMetric centers patches frames hcover hE
  exact (atlasIsometry centers patches frames hcover hE).symm.completeSpace

include hcover hE in
theorem representative_aemeasurable
    [MeasurableSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]
    [BorelSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]
    (a : Space centers patches frames) :
    AEMeasurable (fun x => (⟨x, rep a.val x⟩ : LocalBundleMeasurable.Total (rank := rank) (E := E)))
      (RiemannianVolume.volume (M := M)) := by
  obtain ⟨z, rfl⟩ := ofAtlas_surjective centers patches frames hcover hE a
  apply (BundleAtlasGluing.glued_aemeasurable centers patches frames hcover hE z).congr
  exact Filter.Eventually.mono (AESectionClass.representative_mk (RiemannianVolume.volume (M := M)) _
    (BundleAtlasGluing.glued centers patches frames hcover z))
    fun x hx => congrArg (fun v => (⟨x, v⟩ : LocalBundleMeasurable.Total (rank := rank) (E := E))) hx.symm

end
end YangMillsUniqueness.Geometry.GlobalBundleH1Classes
