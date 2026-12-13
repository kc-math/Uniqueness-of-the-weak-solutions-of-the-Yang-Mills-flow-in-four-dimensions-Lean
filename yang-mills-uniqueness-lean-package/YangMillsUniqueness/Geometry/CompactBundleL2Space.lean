import YangMillsUniqueness.Geometry.BundleAtlasL2Gluing
import YangMillsUniqueness.Geometry.CompactBundleH1Space

/-!
# A constructed complete global L2 bundle coefficient space

The finite cover is produced from compactness. Compatible raw L2 data
glue to genuine measurable global bundle sections and are determined by
that AE section. Actual global H1 section classes have an injective
coefficient inclusion. The norm is the finite-atlas coefficient norm;
it is not silently identified with the intrinsic L2 inner product.
-/

namespace YangMillsUniqueness.Geometry.CompactBundleL2Space
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
abbrev Space : Type _ := BundleAtlasL2Space.Space
  (CompactBundleCover.centers (rank := rank) (E := E)) CompactBundleCover.patches CompactBundleCover.frames

instance completeSpace : CompleteSpace (Space (rank := rank) (E := E)) := by infer_instance

def localValue (i : Index (rank := rank) (E := E)) : Space (rank := rank) (E := E) →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  BundleAtlasL2Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames i

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem norm_localValue_le (i : Index (rank := rank) (E := E)) (z : Space (rank := rank) (E := E)) :
    ‖localValue (rank := rank) (E := E) i z‖≤‖z‖ :=
  BundleAtlasL2Space.norm_localValue_le _ _ _ i z

def coefficient : CompactBundleH1Space.Atlas (rank := rank) (E := E) →L[ℝ] Space (rank := rank) (E := E) :=
  BundleAtlasL2Space.coefficient CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem coefficient_injective : Function.Injective (coefficient (rank := rank) (E := E)) :=
  BundleAtlasL2Space.coefficient_injective _ _ _

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem norm_coefficient_le (z : CompactBundleH1Space.Atlas (rank := rank) (E := E)) :
    ‖coefficient (rank := rank) (E := E) z‖≤‖z‖ := BundleAtlasL2Space.norm_coefficient_le _ _ _ z

def representative (z : Space (rank := rank) (E := E)) (x : M) : TangentSpace I x →L[ℝ] E x :=
  BundleAtlasL2Gluing.glued CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames
    CompactBundleCover.covers z x

theorem representative_coefficients (z : Space (rank := rank) (E := E)) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j : Fin 4,
      BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
        (representative (rank := rank) (E := E) z) y j=localValue (rank := rank) (E := E) i z y j :=
  BundleAtlasL2Gluing.glued_coefficients _ _ _ CompactBundleCover.frame_domain CompactBundleCover.covers z i

theorem representative_ae_injective {z w : Space (rank := rank) (E := E)}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, representative (rank := rank) (E := E) z x=representative (rank := rank) (E := E) w x) : z=w :=
  BundleAtlasL2Gluing.glued_ae_injective _ _ _ CompactBundleCover.frame_domain CompactBundleCover.covers he

def initialCoefficient (z : CompactBundleH1Space.Space (rank := rank) (E := E)) : Space (rank := rank) (E := E) :=
  coefficient (rank := rank) (E := E) ((CompactBundleH1Space.atlasIsometry (rank := rank) (E := E)).symm z)

theorem initialCoefficient_injective : Function.Injective (initialCoefficient (rank := rank) (E := E)) :=
  (coefficient_injective (rank := rank) (E := E)).comp (CompactBundleH1Space.atlasIsometry (rank := rank) (E := E)).symm.injective

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem coefficient_representative (z : CompactBundleH1Space.Atlas (rank := rank) (E := E)) :
    representative (rank := rank) (E := E) (coefficient (rank := rank) (E := E) z)=BundleAtlasGluing.glued CompactBundleCover.centers
      CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.covers z := rfl

theorem initial_representative (z : CompactBundleH1Space.Space (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume,
      representative (rank := rank) (E := E) (initialCoefficient (rank := rank) (E := E) z) x=
        CompactBundleH1Space.representative z x := by
  obtain ⟨a,rfl⟩ := (CompactBundleH1Space.atlasIsometry (rank := rank) (E := E)).surjective z
  have hi : initialCoefficient (rank := rank) (E := E)
      (CompactBundleH1Space.atlasIsometry (rank := rank) (E := E) a)=
      coefficient (rank := rank) (E := E) a :=
    congrArg (coefficient (rank := rank) (E := E))
      ((CompactBundleH1Space.atlasIsometry (rank := rank) (E := E)).symm_apply_apply a)
  rw [hi,coefficient_representative]
  exact Filter.Eventually.mono (AESectionClass.representative_mk RiemannianVolume.volume
    (fun x : M => TangentSpace I x →L[ℝ] E x)
    (BundleAtlasGluing.glued (CompactBundleCover.centers (rank := rank) (E := E))
      CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.covers a)) fun _ hx => hx.symm

variable [MeasurableSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]
  [BorelSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]

theorem representative_aemeasurable (z : Space (rank := rank) (E := E)) :
    AEMeasurable (fun x => (⟨x,representative (rank := rank) (E := E) z x⟩ : LocalBundleMeasurable.Total (rank := rank) (E := E)))
      RiemannianVolume.volume :=
  BundleAtlasL2Gluing.glued_aemeasurable _ _ _ CompactBundleCover.frame_domain CompactBundleCover.covers z

end
end YangMillsUniqueness.Geometry.CompactBundleL2Space
