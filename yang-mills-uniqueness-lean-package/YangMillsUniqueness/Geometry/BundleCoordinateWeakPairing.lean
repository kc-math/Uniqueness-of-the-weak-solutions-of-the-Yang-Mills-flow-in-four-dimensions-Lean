import YangMillsUniqueness.Geometry.BundleTensorMixedPairing
import YangMillsUniqueness.Geometry.BundleTwoTensorCoordinates
import YangMillsUniqueness.Geometry.CompactReferenceMetric

/-! Actual bundle metric pairings of independent one-forms and two-tensors
equal the coordinate inverse-metric contractions. These are pointwise
identities for the same fields in valid adapted frames, not norm-equivalence
contracts or assumptions about a weak solution. -/

namespace YangMillsUniqueness.Geometry.BundleCoordinateWeakPairing
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (horth : CompactReferenceMetric.OrthogonalChanges (rank := rank) (E := E))
local instance (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

include horth in
theorem one_pairing (i : CompactBundleCover.indices (rank := rank) (E := E)) (p : M)
    (B C : ∀ x : M, TangentSpace I x →L[ℝ] E x) {y : Domain}
    (hy : y∈(chartAt Domain p).target) (he : (chartAt Domain p).symm y∈(CompactBundleCover.frames i).baseSet) :
    (∑ a : Fin 4, CompactReferenceMetric.form (rank := rank) ((chartAt Domain p).symm y)
      (B _ (orthonormalFrame _ a)) (C _ (orthonormalFrame _ a)))=
      ∑ j : Fin 4, ∑ k : Fin 4, (metric p y)⁻¹ j k*
        inner ℝ (BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) p B y j)
          (BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) p C y k) := by
  let x := (chartAt Domain p).symm y
  let e := CompactBundleCover.frames i
  have hx : x∈(chartAt Domain p).source := (chartAt Domain p).map_target hy
  have hb (A : ∀ z : M, TangentSpace I z →L[ℝ] E z) (v : TangentSpace I x) :
      e.continuousLinearMapAt ℝ x (A x v)=
        BundleCotangentMetric.form (trivializationAt Domain (TangentSpace I) p) x
          (BundleOneFormCoordinates.coefficients e p A y) v := by
    rw [← BundleOneFormCoordinates.lift_coefficients e p A hx he]
    change e.continuousLinearMapAt ℝ x (e.symmL ℝ x _)=_
    rw [e.continuousLinearMapAt_symmL he,(chartAt Domain p).right_inv hy]
    rfl
  simp_rw [CompactReferenceMetric.form_in_frame horth i he]
  have hsum : (∑ a : Fin 4, inner ℝ (e.continuousLinearMapAt ℝ x (B x (orthonormalFrame x a)))
      (e.continuousLinearMapAt ℝ x (C x (orthonormalFrame x a))))=
      ∑ a : Fin 4, inner ℝ
        (BundleCotangentMetric.form (trivializationAt Domain (TangentSpace I) p) x
          (BundleOneFormCoordinates.coefficients e p B y) (orthonormalFrame x a))
        (BundleCotangentMetric.form (trivializationAt Domain (TangentSpace I) p) x
          (BundleOneFormCoordinates.coefficients e p C y) (orthonormalFrame x a)) := by
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg₂ (inner ℝ) (hb B _) (hb C _)
  rw [hsum]
  exact BundleCotangentMetric.hilbertPairing_eq_inverse
    (trivializationAt Domain (TangentSpace I) p) hx (orthonormalFrame x)
    (BundleOneFormCoordinates.coefficients e p B y) (BundleOneFormCoordinates.coefficients e p C y)

include horth in
theorem tensor_pairing (i : CompactBundleCover.indices (rank := rank) (E := E)) (p : M)
    (B C : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x) {y : Domain}
    (hy : y∈(chartAt Domain p).target) (he : (chartAt Domain p).symm y∈(CompactBundleCover.frames i).baseSet) :
    (∑ a : Fin 4, ∑ b : Fin 4, CompactReferenceMetric.form (rank := rank) ((chartAt Domain p).symm y)
      (B _ (orthonormalFrame _ a) (orthonormalFrame _ b))
      (C _ (orthonormalFrame _ a) (orthonormalFrame _ b)))=
      ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
        ((metric p y)⁻¹ j k*(metric p y)⁻¹ l m)*
          inner ℝ (BundleTwoTensorCoordinates.coefficients (CompactBundleCover.frames i) p B y j l)
            (BundleTwoTensorCoordinates.coefficients (CompactBundleCover.frames i) p C y k m) := by
  let x := (chartAt Domain p).symm y
  let e := CompactBundleCover.frames i
  have hx : x∈(chartAt Domain p).source := (chartAt Domain p).map_target hy
  have hb (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] E z)
      (v w : TangentSpace I x) :
      e.continuousLinearMapAt ℝ x (A x v w)=
        BundleCotangentMetric.tensor (trivializationAt Domain (TangentSpace I) p) x
          (BundleTwoTensorCoordinates.coefficients e p A y) v w := by
    rw [← BundleTwoTensorCoordinates.lift_coefficients e p A hx he]
    rw [BundleTwoTensorCoordinates.target_coordinates e p _ he,(chartAt Domain p).right_inv hy]
  simp_rw [CompactReferenceMetric.form_in_frame horth i he]
  have hsum : (∑ a : Fin 4, ∑ b : Fin 4,
      inner ℝ (e.continuousLinearMapAt ℝ x (B x (orthonormalFrame x a) (orthonormalFrame x b)))
        (e.continuousLinearMapAt ℝ x (C x (orthonormalFrame x a) (orthonormalFrame x b))))=
      ∑ a : Fin 4, ∑ b : Fin 4, inner ℝ
        (BundleCotangentMetric.tensor (trivializationAt Domain (TangentSpace I) p) x
          (BundleTwoTensorCoordinates.coefficients e p B y) (orthonormalFrame x a) (orthonormalFrame x b))
        (BundleCotangentMetric.tensor (trivializationAt Domain (TangentSpace I) p) x
          (BundleTwoTensorCoordinates.coefficients e p C y) (orthonormalFrame x a) (orthonormalFrame x b)) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg₂ (inner ℝ) (hb B _ _) (hb C _ _)
  rw [hsum]
  exact BundleTensorMixedPairing.tensor_pairing_eq_inverse
    (trivializationAt Domain (TangentSpace I) p) hx (orthonormalFrame x)
    (BundleTwoTensorCoordinates.coefficients e p B y) (BundleTwoTensorCoordinates.coefficients e p C y)

end
end YangMillsUniqueness.Geometry.BundleCoordinateWeakPairing
