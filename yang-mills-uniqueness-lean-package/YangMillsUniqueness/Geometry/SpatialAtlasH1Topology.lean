import YangMillsUniqueness.Geometry.BundleSubcoverTopology

/-!
# Spatial chart and cover independence of the complete bundle H1 topology

Join the two actual finite smooth atlases. Both original families are
covering subfamilies of that joint atlas, so both restriction maps are
continuous linear equivalences by the proved Banach inverse argument.
Their composition preserves the same actual global AE section. The H1
norms are equivalent; equality of different chart norms is not claimed.
-/

namespace YangMillsUniqueness.Geometry.SpatialAtlasH1Topology
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (c₀ : ι → M) (p₀ : ∀ i, Patch (c₀ i))
  (f₀ : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [∀ i, MemTrivializationAtlas (f₀ i)]
  (c₁ : κ → M) (p₁ : ∀ k, Patch (c₁ k))
  (f₁ : κ → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [∀ k, MemTrivializationAtlas (f₁ k)]

def joinedCenters : ι ⊕ κ → M := Sum.elim c₀ c₁
def joinedPatches : ∀ k, Patch (joinedCenters c₀ c₁ k)
  | .inl i => p₀ i
  | .inr k => p₁ k
def joinedFrames : ι ⊕ κ → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E) := Sum.elim f₀ f₁
instance joinedFrames_mem (k : ι ⊕ κ) : MemTrivializationAtlas (joinedFrames f₀ f₁ k) := by
  cases k <;> dsimp [joinedFrames] <;> infer_instance

variable (hK₀ : ∀ i, MapsTo (chartAt Domain (c₀ i)).symm (p₀ i).K (f₀ i).baseSet)
  (hK₁ : ∀ k, MapsTo (chartAt Domain (c₁ k)).symm (p₁ k).K (f₁ k).baseSet)
  (hc₀ : ∀ x : M, ∃ i : ι, x ∈ (p₀ i).region)
  (hc₁ : ∀ x : M, ∃ k : κ, x ∈ (p₁ k).region)

set_option linter.defProp false in
def joinedDomain : ∀ k, MapsTo (chartAt Domain (joinedCenters c₀ c₁ k)).symm
    (joinedPatches c₀ p₀ c₁ p₁ k).K (joinedFrames f₀ f₁ k).baseSet
  | .inl i => hK₀ i
  | .inr k => hK₁ k

def leftEquiv : Space (joinedCenters c₀ c₁) (joinedPatches c₀ p₀ c₁ p₁) (joinedFrames f₀ f₁) ≃L[ℝ]
    Space c₀ p₀ f₀ :=
  BundleSubcoverTopology.equivalence (joinedCenters c₀ c₁) (joinedPatches c₀ p₀ c₁ p₁) (joinedFrames f₀ f₁) Sum.inl
    (joinedDomain c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁) hc₀
def rightEquiv : Space (joinedCenters c₀ c₁) (joinedPatches c₀ p₀ c₁ p₁) (joinedFrames f₀ f₁) ≃L[ℝ]
    Space c₁ p₁ f₁ :=
  BundleSubcoverTopology.equivalence (joinedCenters c₀ c₁) (joinedPatches c₀ p₀ c₁ p₁) (joinedFrames f₀ f₁) Sum.inr
    (joinedDomain c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁) hc₁

def equivalence : Space c₀ p₀ f₀ ≃L[ℝ] Space c₁ p₁ f₁ :=
  (leftEquiv c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀).symm.trans (rightEquiv c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₁)

theorem same_global_section (z : Space c₀ p₀ f₀) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      BundleAtlasGluing.glued c₀ p₀ f₀ hc₀ z x =
        BundleAtlasGluing.glued c₁ p₁ f₁ hc₁ (equivalence c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀ hc₁ z) x := by
  let c := joinedCenters c₀ c₁
  let p := joinedPatches c₀ p₀ c₁ p₁
  let f := joinedFrames f₀ f₁
  let hK := joinedDomain c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁
  let hL := BundleSubcoverTopology.fullCover c p Sum.inl hc₀
  let hR := BundleSubcoverTopology.fullCover c p Sum.inr hc₁
  let u := (leftEquiv c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀).symm z
  have hleft := BundleSubcoverTopology.equivalence_same_section c p f Sum.inl hK hc₀ u
  have hright := BundleSubcoverTopology.equivalence_same_section c p f Sum.inr hK hc₁ u
  have hmid : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      BundleAtlasGluing.glued c p f hL u x = BundleAtlasGluing.glued c p f hR u x :=
    BundleAtlasGluing.unique c p f hR u
      (BundleAtlasGluing.glued_ae c p f hL (fun k _ hy => hK k ((p k).patch_compact hy)) u)
  change (∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
    BundleAtlasGluing.glued c p f hL u x =
      BundleAtlasGluing.glued c₀ p₀ f₀ hc₀ ((leftEquiv c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀) u) x) at hleft
  rw [show (leftEquiv c₀ p₀ f₀ c₁ p₁ f₁ hK₀ hK₁ hc₀) u = z from ContinuousLinearEquiv.apply_symm_apply _ z] at hleft
  filter_upwards [hleft, hmid, hright] with x hl hm hr
  exact hl.symm.trans (hm.trans hr)

end
end YangMillsUniqueness.Geometry.SpatialAtlasH1Topology
