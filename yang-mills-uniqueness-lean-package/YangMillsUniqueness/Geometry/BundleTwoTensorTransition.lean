import YangMillsUniqueness.Geometry.BundleTwoTensorCoordinates
import YangMillsUniqueness.Geometry.BundleOneFormTransition

/-! The genuine two-tangent-slot and target-bundle coordinate law. -/

namespace YangMillsUniqueness.Geometry.BundleTwoTensorTransition
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldSobolevChart
open scoped Bundle ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f]

theorem coefficients_at_point (p q : M)
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x) {x : M}
    (hp : x ∈ (chartAt Domain p).source) (hq : x ∈ (chartAt Domain q).source)
    (hx : x ∈ e.baseSet ∩ f.baseSet) (a i : Fin 4) :
    BundleTwoTensorCoordinates.coefficients f p B (chartAt Domain p x) a i =
      e.coordChangeL ℝ f x (∑ b : Fin 4, ∑ c : Fin 4,
        ((fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single a 1)) b *
          (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) c) •
            BundleTwoTensorCoordinates.coefficients e q B (chartAt Domain q x) b c) := by
  have hs : (∑ b : Fin 4, ∑ c : Fin 4,
      ((fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single a 1)) b *
        (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single i 1)) c) •
          BundleTwoTensorCoordinates.coefficients e q B (chartAt Domain q x) b c) =
      e.continuousLinearMapAt ℝ x (B x (frame p x a) (frame p x i)) := by
    simp_rw [BundleTwoTensorCoordinates.coefficients_at_chart e q B hq]
    rw [BundleOneFormTransition.tangent_frame_expansion p q hp hq a,
      BundleOneFormTransition.tangent_frame_expansion p q hp hq i]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [hs, BundleFrameLpTransport.frame_coordinate e f hx,
    BundleTwoTensorCoordinates.coefficients_at_chart f p B hp]

theorem coefficients_chart (p q : M)
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x) {y : Domain}
    (hy : y ∈ (transition p q).source) (hE : (chartAt Domain p).symm y ∈ e.baseSet ∩ f.baseSet) (a i : Fin 4) :
    BundleTwoTensorCoordinates.coefficients f p B y a i =
      e.coordChangeL ℝ f ((chartAt Domain p).symm y) (∑ b : Fin 4, ∑ c : Fin 4,
        ((fderiv ℝ (transition p q) y (EuclideanSpace.single a 1)) b *
          (fderiv ℝ (transition p q) y (EuclideanSpace.single i 1)) c) •
            BundleTwoTensorCoordinates.coefficients e q B (transition p q y) b c) := by
  have h := coefficients_at_point e f p q B ((chartAt Domain p).map_target hy.1) hy.2 hE a i
  rw [(chartAt Domain p).right_inv hy.1] at h
  exact h

end
end YangMillsUniqueness.Geometry.BundleTwoTensorTransition
