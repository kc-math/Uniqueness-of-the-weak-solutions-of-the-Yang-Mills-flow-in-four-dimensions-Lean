import YangMillsUniqueness.Geometry.WeakPrincipalLieDerivative
import YangMillsUniqueness.Geometry.AdjointLieFiber

/-! The actual closed complete compatible H1 atlas of adjoint Lie-valued
one-forms. Values alone define the constraint; the full weak reference
derivative automatically respects it. -/

namespace YangMillsUniqueness.Geometry.PrincipalLieH1Atlas
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)

abbrev Atlas := BundleAtlasH1Space.Space (CompactBundleCover.centers (rank := rank) (E := E))
  CompactBundleCover.patches CompactBundleCover.frames

def space : Submodule ℝ (Atlas (rank := rank) (E := E)) :=
  ⨅ j : CompactBundleCover.indices (rank := rank) (E := E),
    (OneFormH1Subspace.space (CompactBundleCover.patches j).U G.lie).comap
      (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames j).toLinearMap

omit [T2Space M] [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem mem_iff (z : Atlas (rank := rank) (E := E)) : z ∈ space G ↔ ∀ j,
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches j).U, ∀ a,
      OneFormH1Space.value (CompactBundleCover.patches j).U
        (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames j z) y a ∈ G.lie := by
  simp only [space,Submodule.mem_iInf,Submodule.mem_comap,OneFormH1Subspace.mem_space_iff]
  rfl

omit [T2Space M] [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem isClosed : IsClosed (space (E := E) G : Set (Atlas (rank := rank) (E := E))) := by
  simp only [space,Submodule.coe_iInf,Submodule.comap_coe]
  exact isClosed_iInter fun j => (OneFormH1Subspace.isClosed _ G.lie).preimage
    (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames j).continuous

instance complete : CompleteSpace (space (E := E) G) := (isClosed G).completeSpace_coe

variable (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
theorem covariant_mem (z : space (E := E) G) (j : CompactBundleCover.indices (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches j).U, ∀ a i,
      CompactReferenceWeakH1.covariant (CompactBundleCover.frames j) (CompactBundleCover.centers j)
        (CompactBundleCover.patches j) (CompactWeakReferenceTensor.frameDomain j)
        (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames j z.val) y a i ∈ G.lie :=
  WeakPrincipalLieDerivative.covariant_mem G d j _ ((mem_iff G z.val).mp z.property j)

end
end YangMillsUniqueness.Geometry.PrincipalLieH1Atlas
