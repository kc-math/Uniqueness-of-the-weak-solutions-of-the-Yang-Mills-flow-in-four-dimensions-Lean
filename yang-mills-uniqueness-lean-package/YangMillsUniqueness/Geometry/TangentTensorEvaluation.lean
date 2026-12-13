import YangMillsUniqueness.Geometry.BundleCotangentMetric
import YangMillsUniqueness.Geometry.ManifoldTangentMetric

/-! Evaluation and extensionality of actual covariant two-tensors on
the genuine tangent coordinate frame. -/

namespace YangMillsUniqueness.Geometry.TangentTensorEvaluation
noncomputable section
open Bundle Manifold Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem tensor_on_frame (p : M) {x : M} (hx : x ∈ (chartAt Domain p).source)
    (D : Fin 4 → Fin 4 → V) (a i : Fin 4) :
    BundleCotangentMetric.tensor (trivializationAt Domain (TangentSpace I) p) x D (frame p x a) (frame p x i) = D a i := by
  simp only [ManifoldTangentMetric.frame]
  rw [BundleCotangentMetric.tensor_apply, BundleCotangentMetric.form_on_frame _ hx,
    BundleCotangentMetric.form_on_frame _ hx]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem ext_on_frame (p : M) {x : M} (hx : x ∈ (chartAt Domain p).source)
    {B C : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] W}
    (h : ∀ a i : Fin 4, B (frame p x a) (frame p x i) = C (frame p x a) (frame p x i)) : B = C := by
  ext v w
  rw [BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) p) hx v,
    BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) p) hx w]
  simp only [ManifoldTangentMetric.frame] at h
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    h]

end
end YangMillsUniqueness.Geometry.TangentTensorEvaluation
