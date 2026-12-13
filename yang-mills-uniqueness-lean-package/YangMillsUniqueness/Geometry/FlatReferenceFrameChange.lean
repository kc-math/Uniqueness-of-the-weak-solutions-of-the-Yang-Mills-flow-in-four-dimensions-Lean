import YangMillsUniqueness.Geometry.BundleFrameCocycle
import YangMillsUniqueness.Geometry.LocalFrameReferenceH1

/-!
# The affine law of an actual flat-reference coefficient

Differentiate the actual three-frame cocycle and cancel the inverse
transition. The inhomogeneous derivative term is retained with its sign.
-/

namespace YangMillsUniqueness.Geometry.FlatReferenceFrameChange
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (h e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas h] [MemTrivializationAtlas e] [MemTrivializationAtlas f] (p : M)

theorem affine {y : Domain} (hhe : y ∈ SmoothBundleFrame.source h e p)
    (hef : y ∈ SmoothBundleFrame.source e f p) (i : Fin 4) (u : MatrixFiber rank) :
    LocalFrameReferenceH1.coefficients h f p y i (SmoothBundleFrame.field e f p y u) +
      SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i u =
      SmoothBundleFrame.field e f p y (LocalFrameReferenceH1.coefficients h e p y i u) := by
  let x := (chartAt Domain p).symm y
  have hxhe := SmoothBundleFrame.source_frames h e p hhe
  have hxef := SmoothBundleFrame.source_frames e f p hef
  let v := SmoothBundleFrame.inverseField h e p y u
  have hv : SmoothBundleFrame.field h e p y v = u := ContinuousLinearEquiv.apply_symm_apply _ u
  have hinv : SmoothBundleFrame.inverseField h f p y (SmoothBundleFrame.field e f p y u) = v := by
    apply (h.coordChangeL ℝ f x).injective
    change (h.coordChangeL ℝ f x) ((h.coordChangeL ℝ f x).symm (SmoothBundleFrame.field e f p y u)) =
      (h.coordChangeL ℝ f x) v
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change SmoothBundleFrame.field e f p y u = SmoothBundleFrame.field h f p y v
    rw [show SmoothBundleFrame.field h f p y v = SmoothBundleFrame.field e f p y (SmoothBundleFrame.field h e p y v) from
      BundleFrameCocycle.coordinate h e f hxhe.1 hxhe.2 hxef.2 v, hv]
  have hd := BundleFrameCocycle.derivative h e f p hhe hef i v
  rw [hv] at hd
  simp only [LocalFrameReferenceH1.coefficients, neg_apply, ContinuousLinearMap.comp_apply,
    hinv, hd, map_neg]
  change -(SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i u +
    SmoothBundleFrame.field e f p y (SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field h e p) y i v)) +
    SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i u =
    -(SmoothBundleFrame.field e f p y (SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field h e p) y i v))
  abel

end
end YangMillsUniqueness.Geometry.FlatReferenceFrameChange
