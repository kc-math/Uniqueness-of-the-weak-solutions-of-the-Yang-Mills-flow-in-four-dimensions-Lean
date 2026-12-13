import YangMillsUniqueness.Geometry.CompactPrincipalReference
import YangMillsUniqueness.Spatial.OneFormH1Subspace

/-! The full completed weak reference derivative preserves the Lie
subspace in every adapted compact chart. Weak derivatives are obtained
from subspace-valued values; their membership is not a separate input. -/

namespace YangMillsUniqueness.Geometry.WeakPrincipalLieDerivative
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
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
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
theorem covariant_mem (j : CompactBundleCover.indices (rank := rank) (E := E))
    (z : OneFormH1Space.Space (rank := rank) (CompactBundleCover.patches j).U)
    (hz : ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches j).U, ∀ a, OneFormH1Space.value (CompactBundleCover.patches j).U z y a ∈ G.lie) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches j).U, ∀ a i,
      CompactReferenceWeakH1.covariant (CompactBundleCover.frames j) (CompactBundleCover.centers j)
        (CompactBundleCover.patches j) (CompactWeakReferenceTensor.frameDomain j) z y a i ∈ G.lie := by
  have hd := OneFormH1Subspace.derivative_mem (CompactBundleCover.patches j).U G.lie
    (CompactBundleCover.patches j).open_patch z hz
  filter_upwards [hd,hz,WeakReferenceCovariantComponents.covariant_ae (CompactBundleCover.patches j)
    (CompactBundleCover.frames j) (CompactWeakReferenceTensor.frameDomain j) z,
    ae_restrict_mem (CompactBundleCover.patches j).open_patch.measurableSet] with y hd hz hc hy
  intro a i
  rw [hc a i]
  apply G.lie.add_mem
  · apply G.lie.sub_mem (hd a i)
    exact G.lie.sum_mem (fun k _ => G.lie.smul_mem _ (hz k))
  · have hyt := (CompactBundleCover.patches j).patch_target hy
    have hx := CompactBundleCover.frame_domain j hy
    have hs : y ∈ SmoothBundleFrame.source (CompactBundleCover.frames j) (CompactBundleCover.frames j)
        (CompactBundleCover.centers j) :=
      ⟨_,⟨(chartAt Domain (CompactBundleCover.centers j)).map_target hyt,hx,hx⟩,
        (chartAt Domain (CompactBundleCover.centers j)).right_inv hyt⟩
    rw [CompactPrincipalReference.coefficient_action G d j _ hs i]
    exact G.bracket_mem (CompactPrincipalReference.potential_mem_lie G d j _ hs i) (hz a)

end
end YangMillsUniqueness.Geometry.WeakPrincipalLieDerivative
