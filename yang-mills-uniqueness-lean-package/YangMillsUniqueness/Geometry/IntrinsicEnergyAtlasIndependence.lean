import YangMillsUniqueness.Geometry.CompactIntrinsicEnergy
import YangMillsUniqueness.Geometry.BundleReferenceTensorIndependence

/-! Equality of the single intrinsic integral under spatial cover changes,
and its definition on actual completed global weak section AE classes. -/

namespace YangMillsUniqueness.Geometry.IntrinsicEnergyAtlasIndependence
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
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
  (hc : ∀ x, ∃ i, x ∈ (patches i).region)

def density (z : Space centers patches frames) (x : M) : ℝ :=
  CompactReferenceMetric.oneDensity (rank := rank) (BundleAtlasGluing.glued centers patches frames hc z) x +
    CompactReferenceMetric.tensorDensity (rank := rank) (BundleReferenceTensorGluing.glued centers patches frames hK hc z) x

def energy (z : Space centers patches frames) : ℝ := ∫ x, density centers patches frames hK hc z x ∂RiemannianVolume.volume

variable {κ : Type*} [Fintype κ]
  (c₁ : κ → M) (p₁ : ∀ k, Patch (c₁ k))
  (f₁ : κ → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [∀ k, MemTrivializationAtlas (f₁ k)]
  (hK₁ : ∀ k, MapsTo (chartAt Domain (c₁ k)).symm (p₁ k).K (f₁ k).baseSet)
  (hc₁ : ∀ x, ∃ k, x ∈ (p₁ k).region)

theorem density_ae_equal (z : Space centers patches frames) :
    density centers patches frames hK hc z =ᵐ[RiemannianVolume.volume]
      density c₁ p₁ f₁ hK₁ hc₁ (SpatialAtlasH1Topology.equivalence centers patches frames c₁ p₁ f₁ hK hK₁ hc hc₁ z) := by
  filter_upwards [SpatialAtlasH1Topology.same_global_section centers patches frames c₁ p₁ f₁ hK hK₁ hc hc₁ z,
    BundleReferenceTensorIndependence.same_global_tensor centers patches frames c₁ p₁ f₁ hK hK₁ hc hc₁ z] with x ha hb
  exact congrArg₂ (fun a b : ℝ => a+b) (CompactReferenceMetric.oneDensity_congr ha)
    (CompactReferenceMetric.tensorDensity_congr hb)

theorem energy_equal (z : Space centers patches frames) :
    energy centers patches frames hK hc z =
      energy c₁ p₁ f₁ hK₁ hc₁ (SpatialAtlasH1Topology.equivalence centers patches frames c₁ p₁ f₁ hK hK₁ hc hc₁ z) :=
  integral_congr_ae (density_ae_equal centers patches frames hK hc c₁ p₁ f₁ hK₁ hc₁ z)

def onClasses (a : CompactWeakReferenceTensor.Space (rank := rank) (E := E)) : ℝ :=
  CompactIntrinsicEnergy.energy
    ((GlobalBundleH1Classes.atlasEquiv (CompactBundleCover.centers (rank := rank) (E := E))
      CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.covers CompactBundleCover.frame_domain).symm a)

theorem onClasses_ofAtlas (z : CompactWeakReferenceTensor.Atlas (rank := rank) (E := E)) :
    onClasses (GlobalBundleH1Classes.ofAtlas (CompactBundleCover.centers (rank := rank) (E := E))
      CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.covers CompactBundleCover.frame_domain z) =
      CompactIntrinsicEnergy.energy z :=
  congrArg CompactIntrinsicEnergy.energy
    ((GlobalBundleH1Classes.atlasEquiv (CompactBundleCover.centers (rank := rank) (E := E))
      CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.covers CompactBundleCover.frame_domain).symm_apply_apply z)

end
end YangMillsUniqueness.Geometry.IntrinsicEnergyAtlasIndependence
