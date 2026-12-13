import YangMillsUniqueness.Geometry.ReferenceCoefficientForm
import YangMillsUniqueness.Geometry.CompactReferenceWeakH1
import YangMillsUniqueness.Geometry.TangentMetricTransition
import YangMillsUniqueness.Geometry.BundleFrameCocycle

/-!
# Spatial covector law of the actual compact reference coefficients

With a fixed bundle frame, the coefficient is a genuine tangent-linear
endomorphism-valued one-form. Its two spatial chart expressions therefore
obey the actual tangent Jacobian law. The proof uses the actual manifold
derivative construction, rather than an assumed coordinate identity.
-/

namespace YangMillsUniqueness.Geometry.ReferenceSpatialCoefficients
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric ManifoldSobolevChart
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f]

def form (x : M) : TangentSpace I x →L[ℝ] (MatrixFiber rank →L[ℝ] MatrixFiber rank) :=
  ReferenceCoefficientForm.form f (CompactBundleCover.frames (rank := rank) (E := E))
    (CompactReferenceDerivative.partition (rank := rank) (E := E)) x

theorem coordinates (p : M) {x : M} (hx : x ∈ (chartAt Domain p).source) (hf : x ∈ f.baseSet) (i : Fin 4) :
    form f x (frame p x i) = CompactReferenceWeakH1.coefficients f p (chartAt Domain p x) i := by
  have hyt := (chartAt Domain p).map_source hx
  have hyf : (chartAt Domain p).symm (chartAt Domain p x) ∈ f.baseSet := by rwa [(chartAt Domain p).left_inv hx]
  have h := ReferenceCoefficientForm.coordinates f p (CompactBundleCover.frames (rank := rank) (E := E))
    (CompactReferenceDerivative.partition (rank := rank) (E := E))
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E))
    (BundleFrameCocycle.source_of_target f f p hyt ⟨hyf, hyf⟩) i
  have he := congrArg (fun z : M => form f z (frame p z i)) ((chartAt Domain p).left_inv hx)
  exact he.symm.trans h

theorem spatial_change (p q : M) {x : M} (hp : x ∈ (chartAt Domain p).source)
    (hq : x ∈ (chartAt Domain q).source) (hf : x ∈ f.baseSet) (i : Fin 4) :
    CompactReferenceWeakH1.coefficients f p (chartAt Domain p x) i =
      ∑ a : Fin 4, (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) a •
        CompactReferenceWeakH1.coefficients f q (chartAt Domain q x) a := by
  have hv := BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) q) hq (frame p x i)
  have hj := TangentMetricTransition.tangent_jacobian p q hp hq (EuclideanSpace.single i 1)
  change (trivializationAt Domain (TangentSpace I) q).continuousLinearMapAt ℝ x (frame p x i) = _ at hj
  rw [hj] at hv
  calc
    _ = form f x (frame p x i) := (coordinates f p hp hf i).symm
    _ = form f x (∑ a : Fin 4,
        (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) a • frame q x a) :=
      congrArg (form f x) hv
    _ = ∑ a : Fin 4,
        (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) a • form f x (frame q x a) := by
      simp only [map_sum, map_smul]
    _ = _ := Finset.sum_congr rfl fun a _ => congrArg
      (fun v : MatrixFiber rank →L[ℝ] MatrixFiber rank =>
        (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) a • v)
      (coordinates f q hq hf a)

end
end YangMillsUniqueness.Geometry.ReferenceSpatialCoefficients
