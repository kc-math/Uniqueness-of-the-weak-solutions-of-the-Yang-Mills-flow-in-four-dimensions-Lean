import YangMillsUniqueness.Geometry.TangentTensorEvaluation
import YangMillsUniqueness.Geometry.BundleFrameLpTransport
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Actual bundle-valued covariant two-tensors and their coordinate arrays

The tensor takes two genuine tangent vectors and returns a bundle fiber
value. Extraction and reconstruction are inverse on the chart/frame
domain. Target-frame covariance is a consequence of the actual bundle
coordinate change, with the two tangent slots retained.
-/

namespace YangMillsUniqueness.Geometry.BundleTwoTensorCoordinates
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [e.IsLinear ℝ]

def atPoint (p : M) (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x)
    (x : M) (a i : Fin 4) : MatrixFiber rank :=
  e.continuousLinearMapAt ℝ x (B x (frame p x a) (frame p x i))

def coefficients (p : M) (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x)
    (y : Domain) (a i : Fin 4) : MatrixFiber rank := atPoint e p B ((chartAt Domain p).symm y) a i

def lift (p : M) (D : Domain → Fin 4 → Fin 4 → MatrixFiber rank) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (MatrixFiber rank) (E x)) (e.symmL ℝ x)).comp
    (BundleCotangentMetric.tensor (trivializationAt Domain (TangentSpace I) p) x (D (chartAt Domain p x)))

omit [VectorBundle ℝ (MatrixFiber rank) E] in
theorem target_coordinates (p : M) (D : Domain → Fin 4 → Fin 4 → MatrixFiber rank)
    {x : M} (he : x ∈ e.baseSet) (v w : TangentSpace I x) :
    e.continuousLinearMapAt ℝ x (lift e p D x v w) =
      BundleCotangentMetric.tensor (trivializationAt Domain (TangentSpace I) p) x (D (chartAt Domain p x)) v w := by
  change e.continuousLinearMapAt ℝ x (e.symmL ℝ x _) = _
  rw [e.continuousLinearMapAt_symmL he]
  rfl

omit [VectorBundle ℝ (MatrixFiber rank) E] in
theorem coefficients_at_chart (p : M)
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x)
    {x : M} (hx : x ∈ (chartAt Domain p).source) (a i : Fin 4) :
    coefficients e p B (chartAt Domain p x) a i =
      e.continuousLinearMapAt ℝ x (B x (frame p x a) (frame p x i)) := by
  change atPoint e p B ((chartAt Domain p).symm (chartAt Domain p x)) a i = atPoint e p B x a i
  rw [(chartAt Domain p).left_inv hx]

omit [VectorBundle ℝ (MatrixFiber rank) E] in
theorem coefficients_lift (p : M) (D : Domain → Fin 4 → Fin 4 → MatrixFiber rank) {y : Domain}
    (hy : y ∈ (chartAt Domain p).target) (he : (chartAt Domain p).symm y ∈ e.baseSet) (a i : Fin 4) :
    coefficients e p (lift e p D) y a i = D y a i := by
  dsimp only [coefficients, atPoint, lift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  rw [e.continuousLinearMapAt_symmL he,
    TangentTensorEvaluation.tensor_on_frame p ((chartAt Domain p).map_target hy), (chartAt Domain p).right_inv hy]

omit [VectorBundle ℝ (MatrixFiber rank) E] in
theorem coefficients_injective (p : M)
    (B C : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x)
    {y : Domain} (hy : y ∈ (chartAt Domain p).target) (he : (chartAt Domain p).symm y ∈ e.baseSet)
    (h : ∀ a i, coefficients e p B y a i = coefficients e p C y a i) :
    B ((chartAt Domain p).symm y) = C ((chartAt Domain p).symm y) := by
  apply TangentTensorEvaluation.ext_on_frame p ((chartAt Domain p).map_target hy)
  intro a i
  have hc := congrArg (e.symmL ℝ ((chartAt Domain p).symm y)) (h a i)
  simpa only [coefficients, atPoint, e.symmL_continuousLinearMapAt he] using hc

omit [VectorBundle ℝ (MatrixFiber rank) E] in
theorem lift_coefficients (p : M)
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x)
    {x : M} (hx : x ∈ (chartAt Domain p).source) (he : x ∈ e.baseSet) :
    lift e p (coefficients e p B) x = B x := by
  apply TangentTensorEvaluation.ext_on_frame p hx
  intro a i
  have h := coefficients_lift e p (coefficients e p B) ((chartAt Domain p).map_source hx)
    (by rwa [(chartAt Domain p).left_inv hx]) a i
  rw [coefficients_at_chart e p (lift e p (coefficients e p B)) hx,
    coefficients_at_chart e p B hx] at h
  have hc := congrArg (e.symmL ℝ x) h
  simpa only [e.symmL_continuousLinearMapAt he] using hc

variable (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [f.IsLinear ℝ]
  [MemTrivializationAtlas e] [MemTrivializationAtlas f]

theorem frame_coordinates (p : M)
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x)
    {y : Domain} (he : (chartAt Domain p).symm y ∈ e.baseSet ∩ f.baseSet) (a i : Fin 4) :
    f.coordChangeL ℝ e ((chartAt Domain p).symm y) (coefficients f p B y a i) = coefficients e p B y a i :=
  BundleFrameLpTransport.frame_coordinate f e he.symm _

end
end YangMillsUniqueness.Geometry.BundleTwoTensorCoordinates
