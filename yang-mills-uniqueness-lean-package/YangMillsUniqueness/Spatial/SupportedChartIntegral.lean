import YangMillsUniqueness.Spatial.NonlinearChartMeasure

/-! Restrict a genuine supported integral to an actual chart image.
The zero statement is needed only almost everywhere in the actual
ambient domain. No integrability or extension contract is assumed. -/

namespace YangMillsUniqueness.Spatial.SupportedChartIntegral
noncomputable section
open MeasureTheory Set Geometry WeakCoulombAlignment NonlinearChartMeasure
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integral_subset {U S : Set Domain} (hS : MeasurableSet S) (hSU : S⊆U)
    (f : Domain → V) (hz : ∀ᵐ x ∂domainMeasure U,x∉S → f x=0) :
    (∫ x,f x ∂domainMeasure U)=∫ x,f x ∂domainMeasure S := by
  classical
  have he : f =ᵐ[domainMeasure U] S.indicator f := by
    filter_upwards [hz] with x hx
    by_cases h : x∈S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hx h]
  calc
    _ = ∫ x,S.indicator f x ∂domainMeasure U := integral_congr_ae he
    _ = _ := by rw [integral_indicator hS]; exact congrArg (fun μ => ∫ x,f x ∂μ) (Measure.restrict_restrict_of_subset hSU)

theorem image_open (w : Window) : IsOpen w.image :=
  w.chart.isOpen_image_of_subset_source w.open_patch w.patch_source

theorem integral_image (w : Window) {U : Set Domain} (hw : w.image⊆U)
    (f : Domain → V) (hz : ∀ᵐ x ∂domainMeasure U,x∉w.image → f x=0) :
    (∫ x,f x ∂domainMeasure U)=∫ x,f x ∂w.targetMeasure :=
  integral_subset (image_open w).measurableSet hw f hz

theorem integrable_pull (w : Window) (f : Domain → V) (hf : Integrable f w.targetMeasure) :
    Integrable (fun y => jacobian w.chart y • f (w.chart y)) w.sourceMeasure := by
  exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume w.open_patch.measurableSet
    (fun y hy => (w.differentiable (w.patch_source hy)).hasFDerivAt.hasFDerivWithinAt)
    (w.chart.injOn.mono w.patch_source) f).mp hf

end
end YangMillsUniqueness.Spatial.SupportedChartIntegral
