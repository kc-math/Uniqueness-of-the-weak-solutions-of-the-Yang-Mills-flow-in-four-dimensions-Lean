import YangMillsUniqueness.Geometry.ChartMetricDensity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Actual measure transport on a relatively compact smooth chart window

The chart and its inverse are C1 on their actual open domains. Inverse
differentiation proves that the Jacobian is positive. Its extrema on the
compact window, change of variables, and both measure domination bounds
are derived here; none is an analytic input. The measurable zero extension
is used only outside the chart source and has no effect on the window.
-/

namespace YangMillsUniqueness.Spatial.NonlinearChartMeasure
noncomputable section
open MeasureTheory Set Filter Geometry WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

structure Window where
  chart : OpenPartialHomeomorph Domain Domain
  smooth : ContDiffOn ℝ 1 chart chart.source
  inverse_smooth : ContDiffOn ℝ 1 chart.symm chart.target
  K : Set Domain
  compact : IsCompact K
  nonempty : K.Nonempty
  compact_source : K ⊆ chart.source
  U : Set Domain
  open_patch : IsOpen U
  patch_compact : U ⊆ K

def point (e : OpenPartialHomeomorph Domain Domain) (x : Domain) : Domain := by
  classical
  exact if x ∈ e.source then e x else 0

theorem point_measurable (e : OpenPartialHomeomorph Domain Domain) : Measurable (point e) := by
  classical
  exact e.continuousOn.measurable_piecewise continuous_zero.continuousOn e.open_source.measurableSet

theorem point_eq (e : OpenPartialHomeomorph Domain Domain) {x : Domain} (hx : x ∈ e.source) :
    point e x = e x := by simp [point, hx]

theorem point_eventuallyEq (e : OpenPartialHomeomorph Domain Domain) {x : Domain}
    (hx : x ∈ e.source) : point e =ᶠ[𝓝 x] e :=
  Filter.Eventually.mono (e.open_source.mem_nhds hx) fun _ hy => point_eq e hy

def jacobian (e : OpenPartialHomeomorph Domain Domain) (x : Domain) : ℝ :=
  |(fderiv ℝ e x).det|

namespace Window
variable (w : Window)

theorem patch_source : w.U ⊆ w.chart.source := w.patch_compact.trans w.compact_source

theorem differentiable {x : Domain} (hx : x ∈ w.chart.source) : DifferentiableAt ℝ w.chart x :=
  (w.smooth.contDiffAt (w.chart.open_source.mem_nhds hx)).differentiableAt (by norm_num)

theorem inverse_differentiable {x : Domain} (hx : x ∈ w.chart.target) :
    DifferentiableAt ℝ w.chart.symm x :=
  (w.inverse_smooth.contDiffAt (w.chart.open_target.mem_nhds hx)).differentiableAt (by norm_num)

theorem inverse_derivative {x : Domain} (hx : x ∈ w.chart.source) :
    (fderiv ℝ w.chart.symm (w.chart x)).comp (fderiv ℝ w.chart x) =
      ContinuousLinearMap.id ℝ Domain := by
  have h := (w.inverse_differentiable (w.chart.map_source hx)).hasFDerivAt.comp x
    (w.differentiable hx).hasFDerivAt
  have h' : HasFDerivAt (fun y : Domain => y)
      ((fderiv ℝ w.chart.symm (w.chart x)).comp (fderiv ℝ w.chart x)) x :=
    h.congr_of_eventuallyEq (Filter.EventuallyEq.symm (w.chart.eventually_left_inverse hx))
  exact h'.unique (hasFDerivAt_id x)

theorem jacobian_pos {x : Domain} (hx : x ∈ w.chart.source) : 0 < jacobian w.chart x := by
  have h := congrArg (fun L : Domain →L[ℝ] Domain => L.det) (w.inverse_derivative hx)
  have he : (fderiv ℝ w.chart.symm (w.chart x)).det * (fderiv ℝ w.chart x).det = 1 := by
    simpa only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] using h
  exact abs_pos.mpr fun hz => by rw [hz, mul_zero] at he; norm_num at he

theorem jacobian_continuousOn : ContinuousOn (jacobian w.chart) w.chart.source :=
  (ContinuousLinearMap.continuous_det.comp_continuousOn
    (w.smooth.continuousOn_fderiv_of_isOpen w.chart.open_source (by norm_num))).abs

def lower : ℝ := sInf (jacobian w.chart '' w.K)
def upper : ℝ := sSup (jacobian w.chart '' w.K)

theorem lower_pos : 0 < w.lower := by
  obtain ⟨x, hx, he⟩ := (w.compact.image_of_continuousOn
    (w.jacobian_continuousOn.mono w.compact_source)).sInf_mem (w.nonempty.image _)
  change 0 < sInf (jacobian w.chart '' w.K)
  rw [← he]
  exact w.jacobian_pos (w.compact_source hx)

theorem upper_pos : 0 < w.upper := by
  obtain ⟨x, hx, he⟩ := (w.compact.image_of_continuousOn
    (w.jacobian_continuousOn.mono w.compact_source)).sSup_mem (w.nonempty.image _)
  change 0 < sSup (jacobian w.chart '' w.K)
  rw [← he]
  exact w.jacobian_pos (w.compact_source hx)

theorem lower_le {x : Domain} (hx : x ∈ w.K) : w.lower ≤ jacobian w.chart x :=
  csInf_le (w.compact.image_of_continuousOn
    (w.jacobian_continuousOn.mono w.compact_source)).bddBelow (mem_image_of_mem _ hx)

theorem le_upper {x : Domain} (hx : x ∈ w.K) : jacobian w.chart x ≤ w.upper :=
  le_csSup (w.compact.image_of_continuousOn
    (w.jacobian_continuousOn.mono w.compact_source)).bddAbove (mem_image_of_mem _ hx)

def image : Set Domain := w.chart '' w.U
def sourceMeasure : Measure Domain := domainMeasure w.U
def targetMeasure : Measure Domain := domainMeasure w.image
def weightedMeasure : Measure Domain :=
  w.sourceMeasure.withDensity (fun x => ENNReal.ofReal (jacobian w.chart x))

instance source_finite : IsFiniteMeasure w.sourceMeasure := by
  constructor
  change (volume.restrict w.U) Set.univ < ∞
  rw [Measure.restrict_apply_univ]
  exact (measure_mono w.patch_compact).trans_lt w.compact.measure_lt_top

theorem image_open : IsOpen w.image :=
  w.chart.isOpen_image_of_subset_source w.open_patch w.patch_source

theorem point_left_inv {x : Domain} (hx : x ∈ w.U) : point w.chart.symm (point w.chart x) = x := by
  rw [point_eq _ (w.patch_source hx), point_eq _ (w.chart.map_source (w.patch_source hx))]
  exact w.chart.left_inv (w.patch_source hx)

theorem point_right_inv {y : Domain} (hy : y ∈ w.image) : point w.chart (point w.chart.symm y) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [point_eq w.chart.symm (w.chart.map_source (w.patch_source hx)), w.chart.left_inv (w.patch_source hx)]
  exact point_eq _ (w.patch_source hx)

theorem map_weighted : Measure.map (point w.chart) w.weightedMeasure = w.targetMeasure := by
  have hd (x : Domain) (hx : x ∈ w.U) :
      HasFDerivWithinAt (point w.chart) (fderiv ℝ w.chart x) w.U x :=
    ((w.differentiable (w.patch_source hx)).hasFDerivAt.congr_of_eventuallyEq
      (point_eventuallyEq _ (w.patch_source hx))).hasFDerivWithinAt
  have hi : InjOn (point w.chart) w.U := by
    intro x hx y hy he
    exact w.chart.injOn (w.patch_source hx) (w.patch_source hy)
      (by simpa only [point_eq _ (w.patch_source hx), point_eq _ (w.patch_source hy)] using he)
  have him : point w.chart '' w.U = w.image := by
    exact Set.image_congr fun x hx => point_eq _ (w.patch_source hx)
  change Measure.map (point w.chart)
    ((volume.restrict w.U).withDensity (fun x => ENNReal.ofReal |(fderiv ℝ w.chart x).det|)) = _
  rw [map_withDensity_abs_det_fderiv_eq_addHaar volume w.open_patch.measurableSet.nullMeasurableSet hd hi, him]
  rfl

theorem lower_smul_le : ENNReal.ofReal w.lower • w.sourceMeasure ≤ w.weightedMeasure := by
  rw [weightedMeasure, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem w.open_patch.measurableSet] with x hx
  exact ENNReal.ofReal_le_ofReal (w.lower_le (w.patch_compact hx))

theorem weighted_le_upper_smul : w.weightedMeasure ≤ ENNReal.ofReal w.upper • w.sourceMeasure := by
  rw [weightedMeasure, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem w.open_patch.measurableSet] with x hx
  exact ENNReal.ofReal_le_ofReal (w.le_upper (w.patch_compact hx))

theorem source_le_inverse_lower_smul :
    w.sourceMeasure ≤ ENNReal.ofReal w.lower⁻¹ • w.weightedMeasure := by
  have hm0 : ENNReal.ofReal w.lower ≠ 0 := (ENNReal.ofReal_pos.mpr w.lower_pos).ne'
  rw [ENNReal.ofReal_inv_of_pos w.lower_pos]
  calc
    w.sourceMeasure = (ENNReal.ofReal w.lower)⁻¹ •
        (ENNReal.ofReal w.lower • w.sourceMeasure) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := by
      intro s
      exact mul_le_mul_right (w.lower_smul_le s) _

theorem map_source_le :
    Measure.map (point w.chart) w.sourceMeasure ≤ ENNReal.ofReal w.lower⁻¹ • w.targetMeasure := by
  have h := Measure.map_mono w.source_le_inverse_lower_smul (point_measurable w.chart)
  rw [Measure.map_smul _ (point_measurable w.chart).aemeasurable, w.map_weighted] at h
  exact h

theorem map_inverse : Measure.map (point w.chart.symm) w.targetMeasure = w.weightedMeasure := by
  rw [← w.map_weighted, Measure.map_map (point_measurable w.chart.symm) (point_measurable w.chart)]
  have he : (point w.chart.symm ∘ point w.chart) =ᵐ[w.weightedMeasure] id := by
    apply (withDensity_absolutelyContinuous _ _).ae_eq
    filter_upwards [ae_restrict_mem w.open_patch.measurableSet] with x hx
    exact w.point_left_inv hx
  rw [Measure.map_congr he, Measure.map_id]

theorem map_inverse_le :
    Measure.map (point w.chart.symm) w.targetMeasure ≤ ENNReal.ofReal w.upper • w.sourceMeasure := by
  rw [w.map_inverse]
  exact w.weighted_le_upper_smul

theorem quasi_forward : QuasiMeasurePreserving (point w.chart) w.sourceMeasure w.targetMeasure :=
  ⟨point_measurable _, Measure.absolutelyContinuous_of_le_smul w.map_source_le⟩

theorem quasi_inverse : QuasiMeasurePreserving (point w.chart.symm) w.targetMeasure w.sourceMeasure :=
  ⟨point_measurable _, Measure.absolutelyContinuous_of_le_smul w.map_inverse_le⟩

theorem integral_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain → V) :
    (∫ y, f y ∂w.targetMeasure) = ∫ x, jacobian w.chart x • f (w.chart x) ∂w.sourceMeasure := by
  exact integral_image_eq_integral_abs_det_fderiv_smul volume w.open_patch.measurableSet
    (fun x hx => (w.differentiable (w.patch_source hx)).hasFDerivAt.hasFDerivWithinAt)
    (w.chart.injOn.mono w.patch_source) f

end Window
end
end YangMillsUniqueness.Spatial.NonlinearChartMeasure
