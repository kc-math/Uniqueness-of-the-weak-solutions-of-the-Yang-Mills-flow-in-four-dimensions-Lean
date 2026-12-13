import YangMillsUniqueness.Geometry.BundleReferenceTensorGluing
import YangMillsUniqueness.Geometry.SpatialAtlasH1Topology

/-! The global weak reference two-tensor is independent of the finite
admissible spatial chart cover, under the actual same-section H1 equivalence. -/

namespace YangMillsUniqueness.Geometry.BundleReferenceTensorIndependence
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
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
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)] (j : κ → ι)
  (hK : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).K (frames i).baseSet)
  (hcover : ∀ x : M, ∃ k : κ, x ∈ (patches (j k)).region)

theorem subcover_same_tensor (z : Space centers patches frames) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      BundleReferenceTensorGluing.glued centers patches frames hK
        (BundleSubcoverTopology.fullCover centers patches j hcover) z x =
      BundleReferenceTensorGluing.glued (BundleSubcoverTopology.subCenters centers j)
        (BundleSubcoverTopology.subPatches centers patches j) (BundleSubcoverTopology.subFrames frames j)
        (fun k => hK (j k)) hcover (BundleSubcoverTopology.equivalence centers patches frames j hK hcover z) x := by
  apply BundleReferenceTensorGluing.unique
  intro k
  exact BundleReferenceTensorGluing.glued_ae centers patches frames hK
    (BundleSubcoverTopology.fullCover centers patches j hcover) z (j k)

variable (c₀ : ι → M) (p₀ : ∀ i, Patch (c₀ i))
  (f₀ : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [∀ i, MemTrivializationAtlas (f₀ i)]
  (c₁ : κ → M) (p₁ : ∀ k, Patch (c₁ k))
  (f₁ : κ → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [∀ k, MemTrivializationAtlas (f₁ k)]
  (hK₀ : ∀ i, MapsTo (chartAt Domain (c₀ i)).symm (p₀ i).K (f₀ i).baseSet)
  (hK₁ : ∀ k, MapsTo (chartAt Domain (c₁ k)).symm (p₁ k).K (f₁ k).baseSet)
  (hc₀ : ∀ x : M, ∃ i : ι, x ∈ (p₀ i).region) (hc₁ : ∀ x : M, ∃ k : κ, x ∈ (p₁ k).region)

theorem same_global_tensor (z : Space c₀ p₀ f₀) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      BundleReferenceTensorGluing.glued c₀ p₀ f₀ hK₀ hc₀ z x =
        BundleReferenceTensorGluing.glued c₁ p₁ f₁ hK₁ hc₁
          (SpatialAtlasH1Topology.equivalence c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀ hc₁ z) x := by
  let c := SpatialAtlasH1Topology.joinedCenters c₀ c₁
  let p := SpatialAtlasH1Topology.joinedPatches c₀ p₀ c₁ p₁
  let f := SpatialAtlasH1Topology.joinedFrames f₀ f₁
  let hDom := SpatialAtlasH1Topology.joinedDomain c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁
  let hL := BundleSubcoverTopology.fullCover c p Sum.inl hc₀
  let hR := BundleSubcoverTopology.fullCover c p Sum.inr hc₁
  let u := (SpatialAtlasH1Topology.leftEquiv c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀).symm z
  have hleft := subcover_same_tensor c p f Sum.inl hDom hc₀ u
  have hright := subcover_same_tensor c p f Sum.inr hDom hc₁ u
  have hmid : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      BundleReferenceTensorGluing.glued c p f hDom hL u x =
        BundleReferenceTensorGluing.glued c p f hDom hR u x :=
    BundleReferenceTensorGluing.unique c p f hDom hR u
      (BundleReferenceTensorGluing.glued_ae c p f hDom hL u)
  change (∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
    BundleReferenceTensorGluing.glued c p f hDom hL u x =
      BundleReferenceTensorGluing.glued c₀ p₀ f₀ hK₀ hc₀
        ((SpatialAtlasH1Topology.leftEquiv c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀) u) x) at hleft
  rw [show (SpatialAtlasH1Topology.leftEquiv c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀) u = z from
    ContinuousLinearEquiv.apply_symm_apply _ z] at hleft
  filter_upwards [hleft, hmid, hright] with x hl hm hr
  exact hl.symm.trans (hm.trans hr)

theorem ofAtlas_independent (z : Space c₀ p₀ f₀) :
    BundleReferenceTensorGluing.ofAtlas c₀ p₀ f₀ hK₀ hc₀ z =
      BundleReferenceTensorGluing.ofAtlas c₁ p₁ f₁ hK₁ hc₁
        (SpatialAtlasH1Topology.equivalence c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀ hc₁ z) :=
  Quotient.sound (same_global_tensor c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀ hc₁ z)

end
end YangMillsUniqueness.Geometry.BundleReferenceTensorIndependence
