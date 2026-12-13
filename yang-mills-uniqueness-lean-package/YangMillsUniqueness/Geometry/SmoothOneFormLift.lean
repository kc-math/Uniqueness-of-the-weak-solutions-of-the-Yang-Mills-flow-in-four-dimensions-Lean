import YangMillsUniqueness.Geometry.BundleOneFormCoordinates
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection

/-! Actual smoothness of a one-form reconstructed from smooth Euclidean
coordinate arrays. The result is local to the genuine chart/frame domain;
no smooth extension of bundle transitions is assumed. -/

namespace YangMillsUniqueness.Geometry.SmoothOneFormLift
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]

def model (q : Fin 4 → MatrixFiber rank) : Domain →L[ℝ] MatrixFiber rank :=
  ∑ j : Fin 4, (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) j).smulRight (q j)

omit [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [TopologicalSpace (TotalSpace (MatrixFiber rank) E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem model_smooth (q : Domain → Fin 4 → MatrixFiber rank)
    (hq : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => model (q y)) :=
  ContDiff.sum (fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ Domain (MatrixFiber rank)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) j)).contDiff.comp (hq j))

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem coordinates_lift (p : M) (q : Domain → Fin 4 → MatrixFiber rank) {x : M}
    (hx : x ∈ (chartAt Domain p).source ∩ e.baseSet) :
    (((trivializationAt Domain (TangentSpace I) p).continuousLinearMap (RingHom.id ℝ) e)
      (⟨x,BundleOneFormCoordinates.lift e p q x⟩ :
        TotalSpace (Domain →L[ℝ] MatrixFiber rank) (fun x => TangentSpace I x →L[ℝ] E x))).2=
      model (q (chartAt Domain p x)) := by
  ext v
  change e.continuousLinearMapAt ℝ x
    (BundleOneFormCoordinates.lift e p q x ((trivializationAt Domain (TangentSpace I) p).symmL ℝ x v))=_
  simp only [BundleOneFormCoordinates.lift,ContinuousLinearMap.comp_apply,
    e.continuousLinearMapAt_symmL hx.2,BundleCotangentMetric.form_apply,
    model,sum_apply,ContinuousLinearMap.smulRight_apply,PiLp.proj_apply]
  congr 1
  funext j
  congr 1
  change ((trivializationAt Domain (TangentSpace I) p).continuousLinearMapAt ℝ x
    ((trivializationAt Domain (TangentSpace I) p).symmL ℝ x v)) j=v j
  exact congrArg (fun z : Domain => z j)
    ((trivializationAt Domain (TangentSpace I) p).continuousLinearMapAt_symmL hx.1 v)

theorem smoothOn (p : M) (q : Domain → Fin 4 → MatrixFiber rank)
    (hq : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y j)) :
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ (Domain →L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
      (fun x => (⟨x,BundleOneFormCoordinates.lift e p q x⟩ :
        TotalSpace (Domain →L[ℝ] MatrixFiber rank) (fun x => TangentSpace I x →L[ℝ] E x)))
      ((chartAt Domain p).source ∩ e.baseSet) := by
  let eh := (trivializationAt Domain (TangentSpace I) p).continuousLinearMap (RingHom.id ℝ) e
  apply (eh.contMDiffOn_iff (show MapsTo
    (fun x => (⟨x,BundleOneFormCoordinates.lift e p q x⟩ :
      TotalSpace (Domain →L[ℝ] MatrixFiber rank) (fun x => TangentSpace I x →L[ℝ] E x)))
    ((chartAt Domain p).source ∩ e.baseSet) eh.source from fun _ hx => hx)).mpr
  refine ⟨contMDiffOn_id,?_⟩
  have hm : ContMDiffOn I (modelWithCornersSelf ℝ (Domain →L[ℝ] MatrixFiber rank)) (⊤ : ℕ∞)
      (fun x => model (q (chartAt Domain p x))) ((chartAt Domain p).source ∩ e.baseSet) :=
    (model_smooth q hq).contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart (x := p)).mono inter_subset_left)
  apply hm.congr
  intro x hx
  exact coordinates_lift e p q hx

end
end YangMillsUniqueness.Geometry.SmoothOneFormLift
