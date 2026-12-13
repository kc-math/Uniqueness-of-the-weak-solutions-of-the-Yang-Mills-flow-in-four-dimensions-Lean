import YangMillsUniqueness.Geometry.SpatialAtlasH1Topology
import YangMillsUniqueness.Geometry.CocycleH1CurvatureContinuity
import YangMillsUniqueness.Geometry.PrincipalAtlasFiniteRefinement

/-! Literal original matrix one-form H1 convergence of the SAME global
connection deviations implies canonical H1 convergence. Compatibility,
all chart Jacobians, and the complete norm topology come from the actual
finite-atlas equivalence, not a supplied comparison premise. -/
namespace YangMillsUniqueness.Geometry.OriginalConnectionH1Convergence
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

private theorem finite_atlas_tendsto {κ J : Type*} [Fintype J]
    (H : J→Type*) [∀ j,NormedAddCommGroup (H j)] [∀ j,InnerProductSpace ℝ (H j)]
    {P : Submodule ℝ (PiLp 2 H)} {l : Filter κ} {z : κ→P} {z₀ : P}
    (h : ∀ j,Tendsto (fun n=>(z n).val j) l (𝓝 (z₀.val j))) : Tendsto z l (𝓝 z₀) := by
  apply tendsto_subtype_rng.mpr
  have ht := (PiLp.continuous_toLp 2 H).tendsto (fun j=>z₀.val j)
  exact ht.comp (tendsto_pi_nhds.mpr h)

private theorem tendsto_of_homeomorph_inverse {X Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X≃ₜY) {l : Filter κ} {z : κ→Y} {z₀ : Y}
    (h : Tendsto (fun n=>e.symm (z n)) l (𝓝 (e.symm z₀))) : Tendsto z l (𝓝 z₀) := by
  have ht := (e.continuous.tendsto (e.symm z₀)).comp h
  change Tendsto (fun n=>e (e.symm (z n))) l (𝓝 (e (e.symm z₀))) at ht
  simpa only [Homeomorph.apply_symm_apply] using ht

variable {rank : ℕ} {M ι A : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [Fintype A]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (a : PrincipalAtlasFiniteRefinement.Atlas G c A)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)

def originalFrame (j : A) := (CocycleAdjointBundles.ambientCore G c).localTriv (a.frameIndex j)
instance originalFrame_mem (j : A) : MemTrivializationAtlas (originalFrame G c a j) where
  out := ⟨a.frameIndex j,rfl⟩

set_option linter.defProp false in
private def originalDomain (j : A) : MapsTo (chartAt Domain (a.centers j)).symm
    (a.patches j).U (originalFrame G c a j).baseSet :=
  fun _ hy=>a.closed_frame j ((a.patches j).patch_compact hy)

/-- The actual original-to-canonical complete H1 equivalence. -/
def atlasEquiv : BundleAtlasH1Space.Space a.centers a.patches (originalFrame G c a) ≃L[ℝ]
    CompactBundleH1Space.Atlas (rank := rank) (E := AmbientFiber) :=
  (SpatialAtlasH1Topology.equivalence (rank := rank) (M := M) (E := AmbientFiber) centers patches frames
    a.centers a.patches (originalFrame G c a)
      (fun j=>CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) j.val)
      a.closed_frame CompactBundleCover.covers a.covers).symm

/-- The actual original full-patch graph of the SAME canonical deviation. -/
def originalGraph (z : Initial G c) (j : A) : OneFormH1Space.Space (rank := rank) (a.patches j).U :=
  BundleAtlasH1Space.localValue a.centers a.patches (originalFrame G c a) j
    ((atlasEquiv G c a).symm z.val)

theorem same_global_section (z : Initial G c) :
    ∀ᵐ x ∂RiemannianVolume.volume,
      BundleAtlasGluing.glued a.centers a.patches (originalFrame G c a) a.covers
        ((atlasEquiv G c a).symm z.val) x=CompactIntrinsicEnergy.oneForm z.val x := by
  have he := SpatialAtlasH1Topology.same_global_section (rank := rank) (M := M) (E := AmbientFiber) centers patches frames
    a.centers a.patches (originalFrame G c a)
      (fun j=>CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) j.val)
      a.closed_frame CompactBundleCover.covers a.covers z.val
  filter_upwards [he] with x hx
  exact hx.symm

/-- Values identify the original graph; its full weak derivative is then
forced by genuine open-domain weak-gradient uniqueness. -/
theorem originalGraph_value_ae (z : Initial G c) (j : A) :
    ∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      OneFormH1Space.value (a.patches j).U (originalGraph G c a z j) y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j)
          (CompactIntrinsicEnergy.oneForm z.val) y k := by
  have hv := BundleAtlasGluing.glued_coefficients a.centers a.patches (originalFrame G c a)
    a.covers (originalDomain G c a) ((atlasEquiv G c a).symm z.val) j
  have he := (RiemannianPatchAE.ae_iff (a.patches j)).mp
    (ae_restrict_of_ae (same_global_section G c a z))
  filter_upwards [hv,he] with y hv he
  intro k
  exact (hv k).symm.trans (congrArg (fun L=>(originalFrame G c a j).continuousLinearMapAt ℝ _
    (L (ManifoldTangentMetric.frame (a.centers j) ((chartAt Domain (a.centers j)).symm y) k))) he)

theorem originalGraph_eq (z : Initial G c) (j : A)
    (q : OneFormH1Space.Space (rank := rank) (a.patches j).U)
    (hq : ∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      OneFormH1Space.value (a.patches j).U q y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j)
          (CompactIntrinsicEnergy.oneForm z.val) y k) : originalGraph G c a z j=q := by
  apply OneFormH1Space.value_injective (a.patches j).U (a.patches j).open_patch
  apply Lp.ext
  filter_upwards [originalGraph_value_ae G c a z j,hq] with y hz hq
  exact PiLp.ext fun k=>(hz k).trans (hq k).symm

private theorem tendsto_of_originalGraph {κ : Type*} {l : Filter κ}
    (z : κ→Initial G c) (z₀ : Initial G c)
    (hc : ∀ j,Tendsto (fun n=>originalGraph G c a (z n) j) l (𝓝 (originalGraph G c a z₀ j))) :
    Tendsto z l (𝓝 z₀) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_of_homeomorph_inverse (atlasEquiv G c a).toHomeomorph
  exact finite_atlas_tendsto (fun j : A=>(OneFormH1Space.Space (rank := rank) (a.patches j).U : Type _)) hc

/-- Actual original H1 graph convergence gives canonical H1 convergence,
with no canonical norm-convergence, norm-equivalence or compatibility premise. -/
theorem tendsto {κ : Type*} {l : Filter κ} (z : κ→Initial G c) (z₀ : Initial G c)
    (q : κ→∀ j : A,OneFormH1Space.Space (rank := rank) (a.patches j).U)
    (q₀ : ∀ j : A,OneFormH1Space.Space (rank := rank) (a.patches j).U)
    (hq : ∀ n j,∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      OneFormH1Space.value (a.patches j).U (q n j) y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j)
          (CompactIntrinsicEnergy.oneForm (z n).val) y k)
    (hq₀ : ∀ j,∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      OneFormH1Space.value (a.patches j).U (q₀ j) y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j)
          (CompactIntrinsicEnergy.oneForm z₀.val) y k)
    (hc : ∀ j,Tendsto (fun n=>q n j) l (𝓝 (q₀ j))) : Tendsto z l (𝓝 z₀) := by
  apply tendsto_of_originalGraph G c a z z₀
  intro j
  have hn : (fun n=>originalGraph G c a (z n) j)=fun n=>q n j :=
    funext (fun n=>originalGraph_eq G c a (z n) j (q n j) (hq n j))
  rw [hn,originalGraph_eq G c a z₀ j (q₀ j) (hq₀ j)]
  exact hc j

omit [Fintype A] in
private theorem smooth_coefficients_ae (ψ : Test G c) (j : A) :
    ∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j) ψ.oneForm y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j)
          (CompactIntrinsicEnergy.oneForm (SmoothLieBundleTest.h1 (rank := rank) (M := M) (E := AmbientFiber) G (CocycleCanonicalFrames.frameData G c) ψ).val) y k := by
  have he := (RiemannianPatchAE.ae_iff (a.patches j)).mp
    (ae_restrict_of_ae (SmoothLieBundleTest.oneForm_ae G (CocycleCanonicalFrames.frameData G c) ψ))
  filter_upwards [he] with y he
  intro k
  exact congrArg (fun L=>(originalFrame G c a j).continuousLinearMapAt ℝ _
    (L (ManifoldTangentMetric.frame (a.centers j) ((chartAt Domain (a.centers j)).symm y) k))) he

/-- For actual smooth global source deviations, only the literal ORIGINAL
matrix H1 graph convergence is supplied; canonical H1 convergence is derived. -/
theorem smooth_tendsto {κ : Type*} {l : Filter κ} (ψ : κ→Test G c) (z₀ : Initial G c)
    (q : κ→∀ j : A,OneFormH1Space.Space (rank := rank) (a.patches j).U)
    (q₀ : ∀ j : A,OneFormH1Space.Space (rank := rank) (a.patches j).U)
    (hq : ∀ n j,∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      OneFormH1Space.value (a.patches j).U (q n j) y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j) (ψ n).oneForm y k)
    (hq₀ : ∀ j,∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      OneFormH1Space.value (a.patches j).U (q₀ j) y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j)
          (CompactIntrinsicEnergy.oneForm z₀.val) y k)
    (hc : ∀ j,Tendsto (fun n=>q n j) l (𝓝 (q₀ j))) :
    Tendsto (fun n=>SmoothLieBundleTest.h1 (rank := rank) (M := M) (E := AmbientFiber) G (CocycleCanonicalFrames.frameData G c) (ψ n)) l (𝓝 z₀) := by
  apply tendsto G c a _ z₀ q q₀ _ hq₀ hc
  intro n j
  filter_upwards [hq n j,smooth_coefficients_ae G c a (ψ n) j] with y hq he
  intro k
  exact (hq k).trans (he k)

local instance initialTopology : TopologicalSpace (Initial G c) := inferInstance

local instance curvatureTopology [T2Space M] : TopologicalSpace (Curvature G c) := inferInstance

/-- The SAME original smooth source sequence has strongly convergent
actual intrinsic curvatures, with the actual target initial curvature. -/
theorem smooth_curvature_tendsto [T2Space M] {κ : Type*} {l : Filter κ} (ψ : κ→Test G c) (z₀ : Initial G c)
    (q : κ→∀ j : A,OneFormH1Space.Space (rank := rank) (a.patches j).U)
    (q₀ : ∀ j : A,OneFormH1Space.Space (rank := rank) (a.patches j).U)
    (hq : ∀ n j,∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      OneFormH1Space.value (a.patches j).U (q n j) y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j) (ψ n).oneForm y k)
    (hq₀ : ∀ j,∀ᵐ y ∂domainMeasure (a.patches j).U,∀ k : Fin 4,
      OneFormH1Space.value (a.patches j).U (q₀ j) y k=
        BundleOneFormCoordinates.coefficients (originalFrame G c a j) (a.centers j)
          (CompactIntrinsicEnergy.oneForm z₀.val) y k)
    (hc : ∀ j,Tendsto (fun n=>q n j) l (𝓝 (q₀ j))) :
    Tendsto (fun n=>(setting G c).curvature ((setting G c).initialEmbedding
      (SmoothLieBundleTest.h1 (rank := rank) (M := M) (E := AmbientFiber) G (CocycleCanonicalFrames.frameData G c) (ψ n)))) l
        (𝓝 ((setting G c).curvature ((setting G c).initialEmbedding z₀))) :=
  ((CocycleH1CurvatureContinuity.continuous_curvature (rank := rank) (M := M) G c).tendsto z₀).comp
    (smooth_tendsto G c a ψ z₀ q q₀ hq hq₀ hc)

end
end YangMillsUniqueness.Geometry.OriginalConnectionH1Convergence
