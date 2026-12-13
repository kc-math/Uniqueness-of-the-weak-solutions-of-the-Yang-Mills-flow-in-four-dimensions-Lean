import YangMillsUniqueness.Geometry.SpatialAtlasH1Independence
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# A covering subfamily gives the same complete bundle H1 topology

Restriction to the subfamily is an actual continuous linear map of the
closed compatible Hilbert atlases. Reconstruction and the proved spatial
H1 membership theorem make it bijective. The Banach inverse theorem then
gives its continuous linear inverse. No uniform comparison estimate is
postulated, and norm equality is not asserted.
-/

namespace YangMillsUniqueness.Geometry.BundleSubcoverTopology
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space BundleAtlasReconstruction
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
  (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)] (j : κ → ι)

def subCenters : κ → M := fun k => centers (j k)
def subPatches : ∀ k, Patch (subCenters centers j k) := fun k => patches (j k)
def subFrames : κ → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E) := fun k => frames (j k)
instance subFrames_mem (k : κ) : MemTrivializationAtlas (subFrames frames j k) := by
  dsimp [subFrames]
  infer_instance

private def ambientLinear : Space centers patches frames →ₗ[ℝ]
    PiLp 2 (fun k : κ => OneFormH1Space.Space (rank := rank) (patches (j k)).U) where
  toFun z := WithLp.toLp 2 (fun k => localValue centers patches frames (j k) z)
  map_add' z w := by ext k; simp only [PiLp.add_apply, PiLp.toLp_apply, map_add]
  map_smul' c z := by ext k; simp only [PiLp.smul_apply, PiLp.toLp_apply, map_smul, RingHom.id_apply]

def ambientMap : Space centers patches frames →L[ℝ]
    PiLp 2 (fun k : κ => OneFormH1Space.Space (rank := rank) (patches (j k)).U) :=
  { ambientLinear centers patches frames j with
    cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
      (localValue centers patches frames (j k)).continuous) }

variable (hK : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).K (frames i).baseSet)
  (hcover : ∀ x : M, ∃ k : κ, x ∈ (patches (j k)).region)

include hcover in
omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] [Fintype κ] in
theorem fullCover : ∀ x : M, ∃ i : ι, x ∈ (patches i).region :=
  fun x => let ⟨k, hk⟩ := hcover x; ⟨j k, hk⟩
include hK in
omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] [Fintype κ] in
theorem frameDomain : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet :=
  fun i _ hy => hK i ((patches i).patch_compact hy)
include hK in
omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] [Fintype κ] in
theorem subFrameDomain : ∀ k, MapsTo (chartAt Domain (subCenters centers j k)).symm
    (subPatches centers patches j k).U (subFrames frames j k).baseSet :=
  fun k _ hy => hK (j k) ((patches (j k)).patch_compact hy)

include hK hcover in
omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] [Fintype κ] in
theorem represents (z : Space centers patches frames) (k : κ) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches (j k)).region,
      BundleAtlasGluing.glued centers patches frames (fullCover centers patches j hcover) z x =
        LocalBundleH1Space.representative (frames (j k)) (patches (j k))
          (localValue centers patches frames (j k) z) x :=
  BundleAtlasGluing.glued_ae centers patches frames (fullCover centers patches j hcover)
    (frameDomain centers patches frames hK) z (j k)

def projection : Space centers patches frames →L[ℝ]
    Space (subCenters centers j) (subPatches centers patches j) (subFrames frames j) :=
  (ambientMap centers patches frames j).codRestrict _ (fun z =>
    (BundleAtlasReconstruction.assemble (subCenters centers j) (subPatches centers patches j) (subFrames frames j)
      (subFrameDomain centers patches frames j hK)
      (BundleAtlasGluing.glued centers patches frames (fullCover centers patches j hcover) z)
      (fun k => localValue centers patches frames (j k) z)
      (represents centers patches frames j hK hcover z)).property)

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem same_section (z : Space centers patches frames) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      BundleAtlasGluing.glued centers patches frames (fullCover centers patches j hcover) z x =
        BundleAtlasGluing.glued (subCenters centers j) (subPatches centers patches j) (subFrames frames j) hcover
          (projection centers patches frames j hK hcover z) x :=
  BundleAtlasGluing.unique (subCenters centers j) (subPatches centers patches j) (subFrames frames j) hcover _
    (represents centers patches frames j hK hcover z)

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem injective : Function.Injective (projection centers patches frames j hK hcover) := by
  intro z w hzw
  apply BundleAtlasGluing.glued_ae_injective centers patches frames (fullCover centers patches j hcover)
    (frameDomain centers patches frames hK)
  filter_upwards [same_section centers patches frames j hK hcover z,
    same_section centers patches frames j hK hcover w] with x hz hw
  rw [hzw] at hz
  exact hz.trans hw.symm

theorem surjective : Function.Surjective (projection centers patches frames j hK hcover) := by
  intro v
  let A := BundleAtlasGluing.glued (subCenters centers j) (subPatches centers patches j) (subFrames frames j) hcover v
  have hsub : HasLocalH1 (subCenters centers j) (subPatches centers patches j) (subFrames frames j) A :=
    BundleAtlasReconstruction.hasLocalH1_glued _ _ _ (subFrameDomain centers patches frames j hK) hcover v
  have hfull : HasLocalH1 centers patches frames A :=
    SpatialAtlasH1Independence.localH1_forward _ _ _ _ _ _
      (subFrameDomain centers patches frames j hK) hcover hK A hsub
  obtain ⟨w, hw, _hu⟩ := BundleAtlasReconstruction.exists_unique centers patches frames
    (frameDomain centers patches frames hK) (fullCover centers patches j hcover) A hfull
  refine ⟨w, ?_⟩
  apply BundleAtlasGluing.glued_ae_injective (subCenters centers j) (subPatches centers patches j) (subFrames frames j) hcover
    (subFrameDomain centers patches frames j hK)
  filter_upwards [same_section centers patches frames j hK hcover w, hw] with x hs hw
  exact hs.symm.trans hw.symm

def equivalence : Space centers patches frames ≃L[ℝ]
    Space (subCenters centers j) (subPatches centers patches j) (subFrames frames j) :=
  ContinuousLinearEquiv.ofBijective (projection centers patches frames j hK hcover)
    (LinearMap.ker_eq_bot.mpr (injective centers patches frames j hK hcover))
    (LinearMap.range_eq_top.mpr (surjective centers patches frames j hK hcover))

theorem equivalence_same_section (z : Space centers patches frames) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      BundleAtlasGluing.glued centers patches frames (fullCover centers patches j hcover) z x =
        BundleAtlasGluing.glued (subCenters centers j) (subPatches centers patches j) (subFrames frames j) hcover
          (equivalence centers patches frames j hK hcover z) x :=
  same_section centers patches frames j hK hcover z

end
end YangMillsUniqueness.Geometry.BundleSubcoverTopology
