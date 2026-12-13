import YangMillsUniqueness.Geometry.BundleSpatialH1Locality
import YangMillsUniqueness.Geometry.GlobalBundleH1Classes

/-!
# Spatial chart and cover independence of genuine bundle H1 membership

The source cover covers the manifold, and the target frames are valid
on their compact coordinate windows. At each target compact point, an
actual small chart/frame transport is constructed from a source patch.
Compact H1 gluing then produces the whole target-patch representative.
Consequently two such covers define the same actual AE section classes.
No abstract comparison contract is assumed.
-/

namespace YangMillsUniqueness.Geometry.SpatialAtlasH1Independence
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasReconstruction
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
  {ι κ : Type*} (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]
  (otherCenters : κ → M) (otherPatches : ∀ j, Patch (otherCenters j))
  (otherFrames : κ → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ j, MemTrivializationAtlas (otherFrames j)]
  (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)
  (hcover : ∀ x : M, ∃ i : ι, x ∈ (patches i).region)
  (hOtherK : ∀ j, MapsTo (chartAt Domain (otherCenters j)).symm (otherPatches j).K (otherFrames j).baseSet)

include hE hcover hOtherK in
theorem localH1_forward (A : ∀ x : M, TangentSpace I x →L[ℝ] E x)
    (hA : HasLocalH1 centers patches frames A) : HasLocalH1 otherCenters otherPatches otherFrames A := by
  intro j
  apply BundleSpatialH1Locality.on_compact_patch (otherFrames j) (otherCenters j) (otherPatches j) A (hOtherK j)
  intro y hy
  obtain ⟨i, hi⟩ := hcover ((chartAt Domain (otherCenters j)).symm y)
  obtain ⟨z, hz⟩ := hA i
  exact BundleSpatialH1Locality.local_ball_from_patch (otherFrames j) (otherCenters j) A
    (frames i) (centers i) (patches i) (hE i) z hz ((otherPatches j).compact_target hy) hi (hOtherK j hy)

variable (hK : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).K (frames i).baseSet)
  (hOtherCover : ∀ x : M, ∃ j : κ, x ∈ (otherPatches j).region)

include hcover hOtherK hK hOtherCover in
theorem localH1_iff (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) :
    HasLocalH1 centers patches frames A ↔ HasLocalH1 otherCenters otherPatches otherFrames A :=
  ⟨localH1_forward centers patches frames otherCenters otherPatches otherFrames
      (fun i _ hy => hK i ((patches i).patch_compact hy)) hcover hOtherK A,
    localH1_forward otherCenters otherPatches otherFrames centers patches frames
      (fun j _ hy => hOtherK j ((otherPatches j).patch_compact hy)) hOtherCover hK A⟩

variable [Fintype ι] [Fintype κ]

def globalClassesEquiv : GlobalBundleH1Classes.Space centers patches frames ≃
    GlobalBundleH1Classes.Space otherCenters otherPatches otherFrames :=
  Equiv.subtypeEquivRight (fun a => localH1_iff centers patches frames otherCenters otherPatches otherFrames
    hcover hOtherK hK hOtherCover (GlobalBundleH1Classes.rep a))

omit [Fintype ι] [Fintype κ] in
theorem globalClassesEquiv_val (a : GlobalBundleH1Classes.Space centers patches frames) :
    (globalClassesEquiv centers patches frames otherCenters otherPatches otherFrames hcover hOtherK hK hOtherCover a).val = a.val := by
  exact congrArg Subtype.val (Equiv.subtypeEquivRight_apply
    (fun b => localH1_iff centers patches frames otherCenters otherPatches otherFrames
      hcover hOtherK hK hOtherCover (GlobalBundleH1Classes.rep b)) a)

end
end YangMillsUniqueness.Geometry.SpatialAtlasH1Independence
