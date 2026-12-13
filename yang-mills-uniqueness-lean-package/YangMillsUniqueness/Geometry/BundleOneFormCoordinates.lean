import YangMillsUniqueness.Geometry.ManifoldTangentMetric
import YangMillsUniqueness.Geometry.BundleCotangentMetric
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Actual bundle one-forms and their local coefficient arrays

The values are genuine maps from tangent fibers to a vector bundle.
Extraction and reconstruction are inverse on the actual chart/frame
domain. This is a tensorial one-form statement, applicable to connection
differences relative to a reference; it does not replace the affine
change-of-frame law for a connection itself.
-/

namespace YangMillsUniqueness.Geometry.BundleOneFormCoordinates
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [e.IsLinear ℝ]

def coefficients (p : M) (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) (y : Domain) (i : Fin 4) : MatrixFiber rank :=
  let x := (chartAt Domain p).symm y
  e.continuousLinearMapAt ℝ x (A x (frame p x i))

def lift (p : M) (a : Domain → Fin 4 → MatrixFiber rank) (x : M) : TangentSpace I x →L[ℝ] E x :=
  (e.symmL ℝ x).comp (BundleCotangentMetric.form (trivializationAt Domain (TangentSpace I) p) x (a (chartAt Domain p x)))

omit [VectorBundle ℝ (MatrixFiber rank) E] in
theorem coefficients_lift (p : M) (a : Domain → Fin 4 → MatrixFiber rank) {y : Domain}
    (hy : y ∈ (chartAt Domain p).target) (he : (chartAt Domain p).symm y ∈ e.baseSet) (i : Fin 4) :
    coefficients e p (lift e p a) y i = a y i := by
  dsimp only [coefficients, lift]
  rw [ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL he, ManifoldTangentMetric.frame,
    BundleCotangentMetric.form_on_frame _ ((chartAt Domain p).map_target hy), (chartAt Domain p).right_inv hy]

omit [VectorBundle ℝ (MatrixFiber rank) E] in
theorem coefficients_at_chart (p : M) (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) {x : M}
    (hx : x ∈ (chartAt Domain p).source) (i : Fin 4) :
    coefficients e p A (chartAt Domain p x) i = e.continuousLinearMapAt ℝ x (A x (frame p x i)) := by
  dsimp only [coefficients]
  rw [(chartAt Domain p).left_inv hx]

omit [VectorBundle ℝ (MatrixFiber rank) E] in
theorem lift_coefficients (p : M) (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) {x : M}
    (hx : x ∈ (chartAt Domain p).source) (he : x ∈ e.baseSet) :
    lift e p (coefficients e p A) x = A x := by
  ext v
  simp only [lift, ContinuousLinearMap.comp_apply, BundleCotangentMetric.form_apply, map_sum, map_smul,
    coefficients_at_chart e p A hx, e.symmL_continuousLinearMapAt he]
  have hs := congrArg (fun z => A x z) (BundleCotangentMetric.frame_expand
    (trivializationAt Domain (TangentSpace I) p) hx v)
  simpa only [map_sum, map_smul, ManifoldTangentMetric.frame] using hs.symm

variable [MemTrivializationAtlas e]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

theorem coefficients_smooth (p : M) (A : ∀ x : M, TangentSpace I x →L[ℝ] E x)
    {V : Set M} {U : Set Domain}
    (hA : ContMDiffOn I (I.prod (modelWithCornersSelf ℝ (Domain →L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
      (fun x => (⟨x, A x⟩ : TotalSpace (Domain →L[ℝ] MatrixFiber rank) (fun x => TangentSpace I x →L[ℝ] E x))) V)
    (hV : V ⊆ (chartAt Domain p).source ∩ e.baseSet)
    (hU : U ⊆ (chartAt Domain p).target) (hUV : MapsTo (chartAt Domain p).symm U V) (i : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => coefficients e p A y i) U := by
  let eh := (trivializationAt Domain (TangentSpace I) p).continuousLinearMap (RingHom.id ℝ) e
  have hc := (eh.contMDiffOn_iff (show MapsTo
      (fun x => (⟨x, A x⟩ : TotalSpace (Domain →L[ℝ] MatrixFiber rank) (fun x => TangentSpace I x →L[ℝ] E x)))
      V eh.source from fun x hx => hV hx)).mp hA
  have hf := hc.2.comp ((contMDiffOn_chart_symm (x := p)).mono hU) hUV
  apply contMDiffOn_iff_contDiffOn.mp
  exact hf.clm_apply contMDiffOn_const

end
end YangMillsUniqueness.Geometry.BundleOneFormCoordinates
