import YangMillsUniqueness.Geometry.NormalizedTransitionMetric

/-! Exact determinant, density, cometric and one-form Piola laws for
the actual normalized-to-original chart transition. Jacobian invertibility
is derived from the actual smooth inverse on the constructed window. -/

namespace YangMillsUniqueness.Geometry.NormalizedTransitionDensity
noncomputable section
open Bundle Manifold Set MeasureTheory Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open NormalizedTransitionMetric
open scoped Bundle ContDiff Topology Matrix
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem jacobian_det (p q : M) (y : Domain) :
    (jacobianMatrix p q y).det = (fderiv ℝ (NormalizedChartTransitionWindow.transition p q) y).det :=
  LinearMap.det_toMatrix _ _

theorem determinant (p q : M) {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.transition p q).source) :
    (NormalizedChartMetric.metric q y).det = (jacobianMatrix p q y).det^2*
      (ManifoldTangentMetric.metric p (NormalizedChartTransitionWindow.transition p q y)).det := by
  rw [metric_pullback p q hy,MetricDensityPullback.determinant_pullback]

theorem density (p q : M) {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.transition p q).source) :
    ChartMetricGram.density (NormalizedChartMetric.metric q) y =
      NonlinearChartMeasure.jacobian (NormalizedChartTransitionWindow.transition p q) y*
        ChartMetricGram.density (ManifoldTangentMetric.metric p) (NormalizedChartTransitionWindow.transition p q y) := by
  change MetricDensityPullback.density (NormalizedChartMetric.metric q y)=_
  rw [metric_pullback p q hy,MetricDensityPullback.density_pullback,jacobian_det]
  rfl

theorem inverse_metric (p q : M) {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.transition p q).source) :
    (NormalizedChartMetric.metric q y)⁻¹ = (jacobianMatrix p q y)⁻¹*
      (ManifoldTangentMetric.metric p (NormalizedChartTransitionWindow.transition p q y))⁻¹*
        (jacobianMatrix p q y)⁻¹ᵀ := by
  rw [metric_pullback p q hy,MetricDensityPullback.inverse_pullback]

variable {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)

theorem jacobian_unit {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.window d).K) : IsUnit (jacobianMatrix p q y).det := by
  rw [jacobian_det]
  apply isUnit_iff_ne_zero.mpr
  exact abs_pos.mp ((NormalizedChartTransitionWindow.window d).toWindow.jacobian_pos (d.source hy))

theorem metric_flux {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.window d).K) :
    MetricDensityPullback.flux (NormalizedChartMetric.metric q y) =
      |(jacobianMatrix p q y).det| • ((jacobianMatrix p q y)⁻¹*
        MetricDensityPullback.flux (ManifoldTangentMetric.metric p ((NormalizedChartTransitionWindow.window d).chart y))*
          (jacobianMatrix p q y)⁻¹ᵀ) := by
  rw [metric_pullback p q (d.source hy),MetricDensityPullback.flux_pullback]
  rfl

theorem covector_flux {rank : ℕ} {y : Domain}
    (hy : y∈(NormalizedChartTransitionWindow.window d).K) (a : CoefficientFiber rank) :
    MetricDensityPullback.act (MetricDensityPullback.flux (NormalizedChartMetric.metric q y))
      (MetricDensityPullback.act (jacobianMatrix p q y)ᵀ a) =
      |(jacobianMatrix p q y).det| • MetricDensityPullback.act (jacobianMatrix p q y)⁻¹
        (MetricDensityPullback.act
          (MetricDensityPullback.flux (ManifoldTangentMetric.metric p ((NormalizedChartTransitionWindow.window d).chart y))) a) := by
  rw [metric_pullback p q (d.source hy)]
  exact MetricDensityPullback.flux_pullback_field _ _ (jacobian_unit d hy) a

theorem integral_density_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain → V) :
    (∫ x,ChartMetricGram.density (ManifoldTangentMetric.metric p) x • f x
      ∂(NormalizedChartTransitionWindow.window d).toWindow.targetMeasure) =
    ∫ y,ChartMetricGram.density (NormalizedChartMetric.metric q) y •
      f ((NormalizedChartTransitionWindow.window d).chart y)
        ∂(NormalizedChartTransitionWindow.window d).sourceMeasure := by
  rw [(NormalizedChartTransitionWindow.window d).toWindow.integral_image]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (NormalizedChartTransitionWindow.window d).open_patch.measurableSet] with y hy
  rw [smul_smul,density p q ((NormalizedChartTransitionWindow.window d).patch_source hy)]
  rfl

end
end YangMillsUniqueness.Geometry.NormalizedTransitionDensity
