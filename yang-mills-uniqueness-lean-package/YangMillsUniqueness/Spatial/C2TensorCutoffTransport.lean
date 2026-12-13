import YangMillsUniqueness.Spatial.C2TensorPullCoercivity
import YangMillsUniqueness.Spatial.SmoothBallMultiplier

/-! Actual scalar-cutoff commutation for the same two-form chart pull.
All norms refer to genuine original IMAGE restrictions or native cutoff
classes; full-ball covering and geometric comparisons remain separate. -/
namespace YangMillsUniqueness.Spatial.C2TensorCutoffTransport
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature
open C2ChartCoefficients
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (w : Window2) {b : Domain} {r : ℝ}
  (hw : w.toWindow.image⊆Metric.ball b r) (χ : Domain→ℝ) (hχ : Continuous χ)
include hw in
private theorem imageMeasureLe : w.toWindow.targetMeasure≤domainMeasure (Metric.ball b r) :=
  Measure.restrict_mono hw le_rfl
local notation "hμ" => imageMeasureLe w hw

def scalarField (x : Domain) : TensorFiber rank→L[ℝ] TensorFiber rank :=
  χ (w.chart x) • ContinuousLinearMap.id ℝ (TensorFiber rank)

include hχ in
theorem scalarField_continuousOn :
    ContinuousOn (scalarField (rank := rank) w χ) w.chart.source :=
  (hχ.continuousOn.comp w.chart.continuousOn (fun _ _=>mem_univ _)).smul continuousOn_const

def sourceMultiply : Lp (TensorFiber rank) 2 w.sourceMeasure→L[ℝ]
    Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w.toWindow (scalarField w χ)
    (scalarField_continuousOn w χ hχ) 2

theorem sourceMultiply_ae (F : Lp (TensorFiber rank) 2 w.sourceMeasure) :
    sourceMultiply w χ hχ F=ᵐ[w.sourceMeasure] fun x=>χ (w.chart x) • F x := by
  exact CompactChartOperator.multiply_ae w.toWindow (scalarField w χ)
    (scalarField_continuousOn w χ hχ) 2 F

theorem tensorPull_multiply (F : Lp (TensorFiber rank) 2 (domainMeasure (Metric.ball b r))) :
    C2TensorPullCoercivity.tensorPull w hμ (SmoothBallMultiplier.multiply b r χ hχ F)=
      sourceMultiply w χ hχ (C2TensorPullCoercivity.tensorPull w hμ F) := by
  apply Lp.ext
  filter_upwards [CompactChartOperator.pullL_ae w.toWindow (principalField w)
      (principalField_continuousOn w) hμ 2 (by norm_num) (SmoothBallMultiplier.multiply b r χ hχ F),
    sourceMultiply_ae w χ hχ (C2TensorPullCoercivity.tensorPull w hμ F),
    CompactChartOperator.pullL_ae w.toWindow (principalField w)
      (principalField_continuousOn w) hμ 2 (by norm_num) F,
    (NonlinearChartRestriction.quasiFrom w.toWindow hμ).ae
      (SmoothBallMultiplier.multiply_ae b r χ hχ F),
    ae_restrict_mem w.open_patch.measurableSet] with x hp hs hF hm hx
  change C2TensorPullCoercivity.tensorPull w hμ (SmoothBallMultiplier.multiply b r χ hχ F) x=
    principalField w x (SmoothBallMultiplier.multiply b r χ hχ F (NonlinearChartMeasure.point w.chart x)) at hp
  change C2TensorPullCoercivity.tensorPull w hμ F x=
    principalField w x (F (NonlinearChartMeasure.point w.chart x)) at hF
  rw [hp,hs,hF,hm,map_smul,NonlinearChartMeasure.point_eq _ (w.toWindow.patch_source hx)]

theorem norm_weighted_image_le (F : Lp (TensorFiber rank) 2 (domainMeasure (Metric.ball b r))) :
    ‖NonlinearChartRestriction.restrictL hμ 2 (SmoothBallMultiplier.multiply b r χ hχ F)‖≤
      (NonlinearChartLp.pushBound w.toWindow 2*C2TensorPullCoercivity.inverseBound (rank := rank) w)*
        ‖sourceMultiply w χ hχ (C2TensorPullCoercivity.tensorPull w hμ F)‖ := by
  have h := C2TensorPullCoercivity.norm_image_restriction_le w hμ (SmoothBallMultiplier.multiply b r χ hχ F)
  rwa [tensorPull_multiply w hw χ hχ F] at h

theorem norm_pulled_cutoff_le (F : Lp (TensorFiber rank) 2 (domainMeasure (Metric.ball b r))) :
    ‖sourceMultiply w χ hχ (C2TensorPullCoercivity.tensorPull w hμ F)‖≤
      (CompactChartOperator.bound w.toWindow (principalField (rank := rank) w)*
        NonlinearChartLp.pullBound w.toWindow 2)*‖SmoothBallMultiplier.multiply b r χ hχ F‖ := by
  rw [←tensorPull_multiply w hw χ hχ F]
  exact CompactChartOperator.norm_pullL_le w.toWindow (principalField w)
    (principalField_continuousOn w) hμ 2 (by norm_num) _

end
end YangMillsUniqueness.Spatial.C2TensorCutoffTransport
