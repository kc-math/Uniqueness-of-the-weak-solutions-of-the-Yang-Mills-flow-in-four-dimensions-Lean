import YangMillsUniqueness.Spatial.NonlinearChartMeasure

/-! Actual weighted change of variables on an open chart domain. The
input is a pointwise density law; equality of transported measures is
derived using the genuine Jacobian theorem. No compact extension of
the coordinate chart or density is required. -/

namespace YangMillsUniqueness.Geometry.LocalDensityChange
noncomputable section
open MeasureTheory Set Filter Spatial.WeakCoulombAlignment Spatial.NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

theorem map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {j : Y → ℝ≥0∞} (hj : Measurable j) :
    (Measure.map f μ).withDensity j = Measure.map f (μ.withDensity (j ∘ f)) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    setLIntegral_map hs hj hf]
  rfl

variable (e : OpenPartialHomeomorph Domain Domain) (he : ContDiffOn ℝ 1 e e.source)
  {U : Set Domain} (hU : IsOpen U) (hUS : U ⊆ e.source)

include he hU hUS in
theorem jacobian_aemeasurable : AEMeasurable (jacobian e) (domainMeasure U) := by
  classical
  have hc : ContinuousOn (jacobian e) e.source :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (he.continuousOn_fderiv_of_isOpen e.open_source (by norm_num))).abs
  apply (hc.measurable_piecewise continuous_zero.continuousOn e.open_source.measurableSet).aemeasurable.congr
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  simp only [piecewise_eq_of_mem _ _ _ (hUS hx)]

include he hU hUS in
theorem map_jacobian : Measure.map (point e)
    ((domainMeasure U).withDensity (fun x => ENNReal.ofReal (jacobian e x))) = domainMeasure (e '' U) := by
  have hd (x : Domain) (hx : x ∈ U) :
      HasFDerivWithinAt (point e) (fderiv ℝ e x) U x :=
    (((he.contDiffAt (e.open_source.mem_nhds (hUS hx))).differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq
      (point_eventuallyEq e (hUS hx))).hasFDerivWithinAt
  have hi : InjOn (point e) U := by
    intro x hx y hy hxy
    exact e.injOn (hUS hx) (hUS hy) (by simpa only [point_eq e (hUS hx), point_eq e (hUS hy)] using hxy)
  have him : point e '' U = e '' U := Set.image_congr fun x hx => point_eq e (hUS hx)
  change Measure.map (point e) ((volume.restrict U).withDensity
    (fun x => ENNReal.ofReal |(fderiv ℝ e x).det|)) = _
  rw [map_withDensity_abs_det_fderiv_eq_addHaar volume hU.measurableSet.nullMeasurableSet hd hi, him]
  rfl

include he hU hUS in
theorem map_metric_density (j k : Domain → ℝ) (hk : Measurable k)
    (hcov : ∀ x ∈ U, j x = jacobian e x * k (e x)) :
    Measure.map (point e) ((domainMeasure U).withDensity (fun x => ENNReal.ofReal (j x))) =
      (domainMeasure (e '' U)).withDensity (fun y => ENNReal.ofReal (k y)) := by
  have hj : (fun x => ENNReal.ofReal (j x)) =ᵐ[domainMeasure U]
      (fun x => ENNReal.ofReal (jacobian e x)) * ((fun y => ENNReal.ofReal (k y)) ∘ point e) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    simp only [Pi.mul_apply, Function.comp_apply, point_eq e (hUS hx), hcov x hx]
    exact ENNReal.ofReal_mul (show 0 ≤ jacobian e x from abs_nonneg _)
  rw [withDensity_congr_ae hj,
    withDensity_mul₀ (jacobian_aemeasurable e he hU hUS).ennreal_ofReal
      (hk.ennreal_ofReal.comp (point_measurable e)).aemeasurable,
    ← map_density_comp _ (point_measurable e) hk.ennreal_ofReal, map_jacobian e he hU hUS]

end
end YangMillsUniqueness.Geometry.LocalDensityChange
