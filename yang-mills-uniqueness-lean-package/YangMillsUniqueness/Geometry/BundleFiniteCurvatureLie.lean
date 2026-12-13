import YangMillsUniqueness.Geometry.BundleFiniteCurvatureConnection
import YangMillsUniqueness.Geometry.BundleAtlasL2TensorGluing
import YangMillsUniqueness.Geometry.CocycleLieFiberRange
import YangMillsUniqueness.Spatial.WeakCurvatureLie

/-! Lie-valued curvature is a conclusion of the actual weak equations
for admitted L2 bundle connections. The same globally glued alternating
curvature takes every pair of tangent vectors into the intrinsic Lie
fiber outside one volume-null set. No physical H1 premise is used. -/

namespace YangMillsUniqueness.Geometry.BundleFiniteCurvatureLie
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric IntrinsicMetricPatch
open BundleFiniteCurvatureConnection
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem local_mem (a : Deviation (E := E) G) (F : Curvature (rank := rank) (E := E))
    (hF : Satisfies G d a F) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j k : Fin 4, localCurvature i F y j k∈G.lie :=
  WeakCurvatureLie.curvature_mem G (patches i).U (patches i).open_patch
    (localConnection G d i a) (localCurvature i F) (localConnection_lie G d i a) (hF i)

def tensor (A : Graph G d) : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  BundleAtlasL2TensorGluing.compactGlued (curvature G d A).val

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem tensor_on_patch (A : Graph G d) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      ∀ v w : TangentSpace I x, tensor G d A x v w∈AdjointLieFiber.fiber (E := E) G x := by
  apply (RiemannianPatchAE.ae_iff (patches i)).mpr
  have hb := BundleAtlasL2TensorGluing.glued_ae centers patches frames CompactBundleCover.frame_domain
    CompactBundleCover.covers (curvature G d A).val i
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp hb,
    local_mem G d (coefficient G d A) (curvature G d A) A.property i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hb hz hy
  intro v w
  have hf := CompactBundleCover.frame_domain i hy
  apply (AdjointLieFiber.mem_iff G d i hf _).mpr
  change tensor G d A _=_ at hb
  rw [hb]
  simp only [BundleAtlasL2TensorGluing.localTensor]
  rw [BundleTwoTensorCoordinates.target_coordinates (frames i) (centers i) _ hf,
    (chartAt Domain (centers i)).right_inv ((patches i).patch_target hy)]
  simp only [BundleCotangentMetric.tensor_apply,BundleCotangentMetric.form_apply]
  exact G.lie.sum_mem (fun j _ => G.lie.smul_mem _
    (G.lie.sum_mem (fun k _ => G.lie.smul_mem _ (hz j k))))

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem tensor_mem (A : Graph G d) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      tensor G d A x v w∈AdjointLieFiber.fiber (E := E) G x := by
  have hc : (⋃ i : Index (rank := rank) (E := E), (patches i).region)=univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (CompactBundleCover.covers (rank := rank) (E := E) x)
  have h := (ae_restrict_iUnion_iff _ _).mpr (tensor_on_patch G d A)
  rwa [hc,Measure.restrict_univ] at h

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem tensor_alternating (A : Graph G d) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x, tensor G d A x v v=0 :=
  BundleAtlasL2TensorGluing.compact_alternating (curvature G d A)

section Cocycle
variable {ι : Type*} (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def associatedTensor (A : Graph G (CocycleCanonicalFrames.frameData G c)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x :=
  ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (MatrixFiber rank) G.lie) G.lie.orthogonalProjectionOnto).comp
    (tensor G (CocycleCanonicalFrames.frameData G c) A x)

theorem associatedTensor_embedding (A : Graph G (CocycleCanonicalFrames.frameData G c)) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      CocycleAdjointBundles.embed G c x (associatedTensor G c A x v w)=
        tensor G (CocycleCanonicalFrames.frameData G c) A x v w := by
  filter_upwards [tensor_mem G (CocycleCanonicalFrames.frameData G c) A] with x hx
  intro v w
  change G.lie.starProjection (tensor G (CocycleCanonicalFrames.frameData G c) A x v w)=_
  exact G.lie.starProjection_eq_self_iff.mpr ((CocycleLieFiberRange.mem_fiber_iff G c x _).mp (hx v w))

end Cocycle
end
end YangMillsUniqueness.Geometry.BundleFiniteCurvatureLie
