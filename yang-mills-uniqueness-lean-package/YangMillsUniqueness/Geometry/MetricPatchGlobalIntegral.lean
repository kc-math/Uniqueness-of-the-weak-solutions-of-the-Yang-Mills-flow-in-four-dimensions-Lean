import YangMillsUniqueness.Geometry.RiemannianPatchIntegral

/-! Exact scalar integral and integrability transport on the entire
actual open region of a compact metric patch. No ball shape or individual
test-support parametrization is needed. -/

namespace YangMillsUniqueness.Geometry.MetricPatchGlobalIntegral
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric RiemannianChartVolume
open scoped Bundle ContDiff Topology ENNReal
set_option maxHeartbeats 1800000
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem integral_on_patch {f : M → ℝ} (hf : IntegrableOn f s.region RiemannianVolume.volume) :
    (∫ x in s.region, f x ∂RiemannianVolume.volume) =
      ∫ y, density p y*f ((chartAt Domain p).symm y) ∂domainMeasure s.U := by
  have hfm : AEStronglyMeasurable f (patchVolume p s.U) := by
    rw [← RiemannianPatchAE.volume_region s]
    exact hf.aestronglyMeasurable
  rw [RiemannianPatchAE.volume_region s,patchVolume,
    integral_map (inverse_measurable p).aemeasurable hfm,coordinate_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  rw [inverse_eq p (s.patch_target hy)]
  rfl

theorem integrable_on_patch {f : M → ℝ} (hf : IntegrableOn f s.region RiemannianVolume.volume) :
    Integrable (fun y => density p y*f ((chartAt Domain p).symm y)) (domainMeasure s.U) := by
  have hmap : Integrable f (Measure.map (inverse p) (coordinateMeasure p s.U)) := by
    change Integrable f (patchVolume p s.U)
    rw [← RiemannianPatchAE.volume_region s]
    exact hf
  have hco := hmap.comp_aemeasurable (inverse_measurable p).aemeasurable
  have hw := (integrable_withDensity_iff_integrable_smul'
    (density_measurable p).ennreal_ofReal (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hco
  apply hw.congr
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (density_nonneg p y),inverse_eq p (s.patch_target hy)]
  rfl

end
end YangMillsUniqueness.Geometry.MetricPatchGlobalIntegral
