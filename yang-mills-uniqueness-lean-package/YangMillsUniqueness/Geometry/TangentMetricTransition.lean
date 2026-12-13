import YangMillsUniqueness.Geometry.ManifoldTangentMetric

/-! The tangent trivialization transition is the actual coordinate
Jacobian. The Riemannian metric and determinant density therefore obey
their geometric change-of-coordinates laws. -/

namespace YangMillsUniqueness.Geometry.TangentMetricTransition
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldSobolevChart
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem tangent_jacobian (p q : M) {x : M}
    (hp : x ∈ (chartAt Domain p).source) (hq : x ∈ (chartAt Domain q).source) (v : Domain) :
    (trivializationAt Domain (TangentSpace I) q).continuousLinearMapAt ℝ x
      ((trivializationAt Domain (TangentSpace I) p).symmL ℝ x v) =
        fderiv ℝ (transition p q) (chartAt Domain p x) v := by
  let e := trivializationAt Domain (TangentSpace I) p
  let e' := trivializationAt Domain (TangentSpace I) q
  calc
    _ = (e.coordChangeL ℝ e' x) v := by
      rw [Trivialization.coordChangeL_apply' e e' ⟨hp, hq⟩, ← e.mk_symm hp]
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
        ite_eq_left (show x ∈ (trivializationAt Domain (TangentSpace I) q).baseSet from hq)]
      change (e' ⟨x, e.symmL ℝ x v⟩).2 = (e' ⟨x, e.symm x v⟩).2
      rw [e.symmL_apply hp]
    _ = (tangentBundleCore I M).coordChange (achart Domain p) (achart Domain q) x v :=
      (tangentBundleCore I M).localTriv_coordChange_eq (achart Domain p) (achart Domain q) ⟨hp, hq⟩ v
    _ = _ := by
      rw [tangentBundleCore_coordChange_achart]
      simp only [extChartAt_coe, extChartAt_coe_symm, I, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, Set.range_id]
      change (fderivWithin ℝ (fun y => chartAt Domain q ((chartAt Domain p).symm y))
        Set.univ (chartAt Domain p x)) v = _
      rw [fderivWithin_univ]
      rfl

def jacobianMatrix (p q : M) (y : Domain) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ (transition p q) y).toLinearMap

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem jacobianMatrix_apply (p q : M) (y : Domain) (a i : Fin 4) :
    jacobianMatrix p q y a i = (fderiv ℝ (transition p q) y (EuclideanSpace.single i 1)) a := by
  simp only [jacobianMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]

theorem gram_covariance (p q : M) {x : M}
    (hp : x ∈ (chartAt Domain p).source) (hq : x ∈ (chartAt Domain q).source) :
    gram p x = (jacobianMatrix p q (chartAt Domain p x)).transpose * gram q x *
      jacobianMatrix p q (chartAt Domain p x) := by
  ext i j
  have h := BundleCoordinateGram.gram_change
    (trivializationAt Domain (TangentSpace I) p) (trivializationAt Domain (TangentSpace I) q) hq i j
  simp only [BundleCoordinateGram.frame, tangent_jacobian p q hp hq] at h
  change BundleCoordinateGram.gram (trivializationAt Domain (TangentSpace I) p) x i j = _
  rw [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, jacobianMatrix_apply,
    Finset.sum_mul, gram]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem metric_covariance (p q : M) {y : Domain} (hy : y ∈ (transition p q).source) :
    metric p y = (jacobianMatrix p q y).transpose * metric q (transition p q y) * jacobianMatrix p q y := by
  have hp : (chartAt Domain p).symm y ∈ (chartAt Domain p).source := (chartAt Domain p).map_target hy.1
  have hq : (chartAt Domain p).symm y ∈ (chartAt Domain q).source := hy.2
  have h := gram_covariance p q hp hq
  rw [(chartAt Domain p).right_inv hy.1] at h
  simpa only [metric, transition, OpenPartialHomeomorph.trans_apply,
    (chartAt Domain q).left_inv hq] using h

theorem density_covariance (p q : M) {y : Domain} (hy : y ∈ (transition p q).source) :
    ChartMetricGram.density (metric p) y =
      |(fderiv ℝ (transition p q) y).det| * ChartMetricGram.density (metric q) (transition p q y) := by
  have hd := congrArg Matrix.det (metric_covariance p q hy)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  have hj : (jacobianMatrix p q y).det = (fderiv ℝ (transition p q) y).det :=
    LinearMap.det_toMatrix _ _
  rw [hj] at hd
  unfold ChartMetricGram.density
  rw [hd, show (fderiv ℝ (transition p q) y).det * (metric q (transition p q y)).det *
      (fderiv ℝ (transition p q) y).det =
      (fderiv ℝ (transition p q) y).det ^ 2 * (metric q (transition p q y)).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end
end YangMillsUniqueness.Geometry.TangentMetricTransition
