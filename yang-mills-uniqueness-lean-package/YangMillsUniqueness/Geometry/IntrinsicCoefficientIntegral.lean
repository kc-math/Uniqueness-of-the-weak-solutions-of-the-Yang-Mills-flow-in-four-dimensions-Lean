import YangMillsUniqueness.Geometry.IntrinsicPatchEnergy

/-! Actual integrability of the inverse-metric L2 contractions for
the genuine coordinate volume, not merely their Lebesgue density products. -/

namespace YangMillsUniqueness.Geometry.IntrinsicCoefficientIntegral
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldIntrinsicEnergy IntrinsicMetricPatch IntrinsicMetricPatch.Patch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : Patch p) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem one (A : Lp (OneFiber V) 2 (domainMeasure s.U)) :
    Integrable (fun y => oneNormSq p y (A y)) (RiemannianChartVolume.coordinateMeasure p s.U) := by
  rw [RiemannianChartVolume.coordinateMeasure]
  apply (integrable_withDensity_iff_integrable_smul'
    (RiemannianChartVolume.density_measurable p).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  have hi := (s.one_integrable_and_bounds A).1
  change Integrable (fun y => RiemannianChartVolume.density p y * oneNormSq p y (A y)) (domainMeasure s.U) at hi
  simpa only [ENNReal.toReal_ofReal (RiemannianChartVolume.density_nonneg p _), smul_eq_mul] using hi

theorem tensor (B : Lp (TwoFiber V) 2 (domainMeasure s.U)) :
    Integrable (fun y => tensorNormSq p y (fun i j => B y i j)) (RiemannianChartVolume.coordinateMeasure p s.U) := by
  rw [RiemannianChartVolume.coordinateMeasure]
  apply (integrable_withDensity_iff_integrable_smul'
    (RiemannianChartVolume.density_measurable p).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  have hi := (s.tensor_integrable_and_bounds B).1
  change Integrable (fun y => RiemannianChartVolume.density p y * tensorNormSq p y (fun i j => B y i j)) (domainMeasure s.U) at hi
  simpa only [ENNReal.toReal_ofReal (RiemannianChartVolume.density_nonneg p _), smul_eq_mul] using hi

end
end YangMillsUniqueness.Geometry.IntrinsicCoefficientIntegral
