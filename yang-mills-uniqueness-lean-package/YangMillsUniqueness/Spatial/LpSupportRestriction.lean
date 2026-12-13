import YangMillsUniqueness.Spatial.NonlinearChartRestriction

/-! A full native Lp norm equals its genuine restricted norm when the
SAME class vanishes AE off the smaller domain. No overlap coercivity is
assumed, and the support fact must be proved for actual cutoff pieces. -/
namespace YangMillsUniqueness.Spatial.LpSupportRestriction
noncomputable section
open MeasureTheory Set Filter Geometry WeakCoulombAlignment
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U W : Set Domain} (hWU : W⊆U) (hW : MeasurableSet W)
  (p : ℝ≥0∞) [Fact (1≤p)] (F : Lp V p (domainMeasure U))
  (hz : ∀ᵐ x ∂domainMeasure U,x∉W→F x=0)

omit [NormedSpace ℝ V] [Fact (1≤p)] in
include hz in
theorem indicator_ae : W.indicator F=ᵐ[domainMeasure U] F := by
  filter_upwards [hz] with x hx
  by_cases h : x∈W
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h,hx h]

include hz hW in
theorem norm_restrict_eq :
    ‖NonlinearChartRestriction.restrictL (Measure.restrict_mono hWU le_rfl) p F‖=‖F‖ := by
  have hm : (domainMeasure U).restrict W=domainMeasure W := by
    change (volume.restrict U).restrict W=volume.restrict W
    rw [Measure.restrict_restrict hW,inter_eq_left.mpr hWU]
  rw [Lp.norm_def,eLpNorm_congr_ae (NonlinearChartRestriction.restrictL_ae
    (Measure.restrict_mono hWU le_rfl) p F),Lp.norm_def]
  congr 1
  change eLpNorm F p (domainMeasure W)=eLpNorm F p (domainMeasure U)
  rw [←hm,←eLpNorm_indicator_eq_eLpNorm_restrict hW.nullMeasurableSet]
  exact eLpNorm_congr_ae (indicator_ae p F hz)

end
end YangMillsUniqueness.Spatial.LpSupportRestriction
