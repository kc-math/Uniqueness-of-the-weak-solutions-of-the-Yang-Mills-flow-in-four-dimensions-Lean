import YangMillsUniqueness.Geometry.NormalizedChartTransitionWindow
import YangMillsUniqueness.Geometry.NormalizedChartMetric
import YangMillsUniqueness.Geometry.TangentMetricTransition
import YangMillsUniqueness.Geometry.MetricDensityPullback

/-! The actual metric pullback from an original chart at p to normalized
coordinates at q. The centers may differ. The Jacobian factorization and
metric identity follow from the actual smooth atlas and normalization. -/

namespace YangMillsUniqueness.Geometry.NormalizedTransitionMetric
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology Matrix BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]

def linearMatrix (q : M) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (OrthonormalChartCoordinates.linear q).toContinuousLinearMap.toLinearMap

def jacobianMatrix (p q : M) (y : Domain) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (fderiv ℝ (NormalizedChartTransitionWindow.transition p q) y).toLinearMap

theorem linearMatrix_apply (q : M) (a i : Fin 4) :
    linearMatrix q a i = (OrthonormalChartCoordinates.linear q (EuclideanSpace.single i 1)) a := by
  simp only [linearMatrix,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr,ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_coe]

theorem jacobianMatrix_apply (p q : M) (y : Domain) (a i : Fin 4) :
    jacobianMatrix p q y a i =
      (fderiv ℝ (NormalizedChartTransitionWindow.transition p q) y (EuclideanSpace.single i 1)) a := by
  simp only [jacobianMatrix,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr,ContinuousLinearMap.coe_coe]

theorem transition_factor (p q : M) :
    NormalizedChartTransitionWindow.transition p q =
      ManifoldSobolevChart.transition q p ∘ OrthonormalChartCoordinates.forward q := rfl

theorem forward_source (p q : M) {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.transition p q).source) :
    OrthonormalChartCoordinates.forward q y∈(ManifoldSobolevChart.transition q p).source :=
  ⟨hy.1,hy.2⟩

theorem fderiv_transition (p q : M) {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.transition p q).source) :
    fderiv ℝ (NormalizedChartTransitionWindow.transition p q) y =
      (fderiv ℝ (ManifoldSobolevChart.transition q p) (OrthonormalChartCoordinates.forward q y)).comp
        (OrthonormalChartCoordinates.linear q).toContinuousLinearMap := by
  have hf := ((ManifoldSobolevChart.transition_smooth q p).contDiffAt
    ((ManifoldSobolevChart.transition q p).open_source.mem_nhds (forward_source p q hy))).differentiableAt
    (by simp)
  have hg : DifferentiableAt ℝ (OrthonormalChartCoordinates.forward q) y :=
    ((OrthonormalChartCoordinates.forward_smooth q).differentiable (by simp)) y
  rw [transition_factor,fderiv_comp y hf hg,OrthonormalChartCoordinates.fderiv_forward]

theorem jacobian_factor (p q : M) {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.transition p q).source) :
    jacobianMatrix p q y =
      TangentMetricTransition.jacobianMatrix q p (OrthonormalChartCoordinates.forward q y)*linearMatrix q := by
  simp only [jacobianMatrix,fderiv_transition p q hy,ContinuousLinearMap.coe_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _

theorem metric_linear (q : M) (y : Domain) :
    NormalizedChartMetric.metric q y = MetricDensityPullback.pullback (linearMatrix q)
      (ManifoldTangentMetric.metric q (OrthonormalChartCoordinates.forward q y)) := by
  ext i j
  rw [NormalizedChartMetric.metric_entry]
  simp only [MetricDensityPullback.pullback,Matrix.mul_apply,Matrix.transpose_apply,
    linearMatrix_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem metric_pullback (p q : M) {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.transition p q).source) :
    NormalizedChartMetric.metric q y = MetricDensityPullback.pullback (jacobianMatrix p q y)
      (ManifoldTangentMetric.metric p (NormalizedChartTransitionWindow.transition p q y)) := by
  rw [metric_linear,TangentMetricTransition.metric_covariance q p (forward_source p q hy),
    jacobian_factor p q hy]
  simp only [MetricDensityPullback.pullback,Matrix.transpose_mul,Matrix.mul_assoc,transition_factor,
    Function.comp_apply]

theorem window_jacobian (p q : M) {b : Domain} {r : ℝ}
    (d : NormalizedChartTransitionWindow.Data p q b r) (y : Domain) (a i : Fin 4) :
    jacobianMatrix p q y a i = C2ChartCoefficients.jacobian (NormalizedChartTransitionWindow.window d) y i a :=
  jacobianMatrix_apply p q y a i

theorem metric_pullback_window {p q : M} {b : Domain} {r : ℝ}
    (d : NormalizedChartTransitionWindow.Data p q b r) {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.window d).K) :
    NormalizedChartMetric.metric q y = MetricDensityPullback.pullback (jacobianMatrix p q y)
      (ManifoldTangentMetric.metric p ((NormalizedChartTransitionWindow.window d).chart y)) :=
  metric_pullback p q (d.source hy)

end
end YangMillsUniqueness.Geometry.NormalizedTransitionMetric
