import YangMillsUniqueness.Geometry.SmoothBundleFrame
import YangMillsUniqueness.Geometry.OperatorFieldDerivative

/-!
# Differentiating the genuine bundle-frame cocycle

The coordinate transitions are the actual trivialization maps. Their
composition identity holds on a neighborhood where all frames are
valid. The ordinary Frechet product rule differentiates that identity.
-/

namespace YangMillsUniqueness.Geometry.BundleFrameCocycle
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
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

omit [IsManifold I (⊤ : ℕ∞) M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] in
theorem source_of_target {y : Domain} (hyt : y ∈ (chartAt Domain p).target)
    (hy : (chartAt Domain p).symm y ∈ e.baseSet ∩ f.baseSet) :
    y ∈ SmoothBundleFrame.source e f p :=
  ⟨(chartAt Domain p).symm y, ⟨(chartAt Domain p).map_target hyt, hy⟩,
    (chartAt Domain p).right_inv hyt⟩

omit [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem coordinate {x : M} (hh : x ∈ h.baseSet) (he : x ∈ e.baseSet) (hf : x ∈ f.baseSet)
    (u : MatrixFiber rank) : h.coordChangeL ℝ f x u = e.coordChangeL ℝ f x (h.coordChangeL ℝ e x u) := by
  let v := h.symmL ℝ x u
  have h1 := BundleFrameLpTransport.frame_coordinate h f ⟨hh, hf⟩ v
  have h2 := BundleFrameLpTransport.frame_coordinate h e ⟨hh, he⟩ v
  have h3 := BundleFrameLpTransport.frame_coordinate e f ⟨he, hf⟩ v
  have hv : h.continuousLinearMapAt ℝ x v = u := h.continuousLinearMapAt_symmL hh u
  rw [hv] at h1 h2
  exact h1.trans ((congrArg (fun z => e.coordChangeL ℝ f x z) h2).trans h3).symm

theorem derivative {y : Domain} (hhe : y ∈ SmoothBundleFrame.source h e p)
    (hef : y ∈ SmoothBundleFrame.source e f p) (i : Fin 4) (u : MatrixFiber rank) :
    SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field h f p) y i u =
      SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i (SmoothBundleFrame.field h e p y u) +
      SmoothBundleFrame.field e f p y (SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field h e p) y i u) := by
  have hxhe := SmoothBundleFrame.source_frames h e p hhe
  have hxef := SmoothBundleFrame.source_frames e f p hef
  have hhf := source_of_target h f p (SmoothBundleFrame.source_target e f p hef) ⟨hxhe.1, hxef.2⟩
  have hd (a b : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
      [MemTrivializationAtlas a] [MemTrivializationAtlas b]
      (hab : y ∈ SmoothBundleFrame.source a b p) : DifferentiableAt ℝ (SmoothBundleFrame.field a b p) y :=
    ((SmoothBundleFrame.field_smooth a b p).contDiffAt ((SmoothBundleFrame.source_open a b p).mem_nhds hab)).differentiableAt (by simp)
  have heq : (fun z => SmoothBundleFrame.field h f p z u) =ᶠ[𝓝 y]
      fun z => SmoothBundleFrame.field e f p z (SmoothBundleFrame.field h e p z u) := by
    filter_upwards [(SmoothBundleFrame.source_open h e p).mem_nhds hhe,
      (SmoothBundleFrame.source_open e f p).mem_nhds hef] with z hz1 hz2
    exact coordinate h e f (SmoothBundleFrame.source_frames h e p hz1).1
      (SmoothBundleFrame.source_frames h e p hz1).2 (SmoothBundleFrame.source_frames e f p hz2).2 u
  have hdir := congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L (EuclideanSpace.single i 1))
    (heq.fderiv_eq (𝕜 := ℝ))
  rw [OperatorFieldDerivative.apply_const (hd h f hhf),
    OperatorFieldDerivative.apply (hd e f hef) ((hd h e hhe).clm_apply (differentiableAt_const (c := u))),
    OperatorFieldDerivative.apply_const (hd h e hhe)] at hdir
  exact hdir

end
end YangMillsUniqueness.Geometry.BundleFrameCocycle
