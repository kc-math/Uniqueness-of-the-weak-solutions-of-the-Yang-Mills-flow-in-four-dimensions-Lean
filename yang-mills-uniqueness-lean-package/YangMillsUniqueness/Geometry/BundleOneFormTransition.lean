import YangMillsUniqueness.Geometry.BundleOneFormCoordinates
import YangMillsUniqueness.Geometry.BundleFrameLpTransport
import YangMillsUniqueness.Geometry.TangentMetricTransition

/-! The actual bundle one-form coefficient law combines the genuine
tangent Jacobian with the actual target-bundle transition. The formula
is derived for every tangent-to-bundle linear map, without smoothness of
the one-form. This is the tensor law for one-forms/differences; affine
connection transformations retain their separate inhomogeneous term. -/

namespace YangMillsUniqueness.Geometry.BundleOneFormTransition
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldSobolevChart
open scoped Bundle ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem tangent_frame_expansion (p q : M) {x : M}
    (hp : x ∈ (chartAt Domain p).source) (hq : x ∈ (chartAt Domain q).source) (i : Fin 4) :
    frame p x i = ∑ a : Fin 4, (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) a • frame q x a := by
  have h := BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) q) hq (frame p x i)
  simpa only [frame, BundleCoordinateGram.frame, TangentMetricTransition.tangent_jacobian p q hp hq] using h

variable {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e] [MemTrivializationAtlas f]

theorem coefficients_at_point (p q : M) (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) {x : M}
    (hp : x ∈ (chartAt Domain p).source) (hq : x ∈ (chartAt Domain q).source)
    (hx : x ∈ e.baseSet ∩ f.baseSet) (i : Fin 4) :
    BundleOneFormCoordinates.coefficients f p A (chartAt Domain p x) i =
      e.coordChangeL ℝ f x (∑ a : Fin 4,
        (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) a •
          BundleOneFormCoordinates.coefficients e q A (chartAt Domain q x) a) := by
  have hs : (∑ a : Fin 4,
      (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) a •
        BundleOneFormCoordinates.coefficients e q A (chartAt Domain q x) a) =
      e.continuousLinearMapAt ℝ x (A x (frame p x i)) := by
    simp_rw [BundleOneFormCoordinates.coefficients_at_chart e q A hq]
    rw [tangent_frame_expansion p q hp hq i, map_sum, map_sum]
    simp only [map_smul]
  rw [hs, BundleFrameLpTransport.frame_coordinate e f hx,
    BundleOneFormCoordinates.coefficients_at_chart f p A hp]

theorem coefficients_chart (p q : M) (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) {y : Domain}
    (hy : y ∈ (transition p q).source) (hE : (chartAt Domain p).symm y ∈ e.baseSet ∩ f.baseSet) (i : Fin 4) :
    BundleOneFormCoordinates.coefficients f p A y i =
      e.coordChangeL ℝ f ((chartAt Domain p).symm y) (∑ a : Fin 4,
        (fderiv ℝ (transition p q) y (EuclideanSpace.single i 1)) a •
          BundleOneFormCoordinates.coefficients e q A (transition p q y) a) := by
  have h := coefficients_at_point e f p q A ((chartAt Domain p).map_target hy.1) hy.2 hE i
  rw [(chartAt Domain p).right_inv hy.1] at h
  exact h

end
end YangMillsUniqueness.Geometry.BundleOneFormTransition
