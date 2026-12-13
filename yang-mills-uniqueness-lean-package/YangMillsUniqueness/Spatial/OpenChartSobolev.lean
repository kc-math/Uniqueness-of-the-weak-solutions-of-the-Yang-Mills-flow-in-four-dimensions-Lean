import YangMillsUniqueness.Spatial.ChartLocalWindows
import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization
import YangMillsUniqueness.Spatial.NonlinearChartSobolev

/-!
# Actual W1,2 chart chain rule on arbitrary open source domains

Restrict the given L2 pair to a ball about each image point, use the
proved ball theorem on a smaller compact chart window, and patch the
literal weak identities. The final value and gradient are the actual
bounded composition and Jacobian-action maps, with their existing bounds.
-/

namespace YangMillsUniqueness.Spatial.OpenChartSobolev
noncomputable section
open MeasureTheory Geometry Set Filter Metric WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (w : Window) {U : Set Domain} (hw : w.image ⊆ U)

include hw in
theorem image_measure_le : w.targetMeasure ≤ domainMeasure U :=
  Measure.restrict_mono_set volume hw

def valueL : Lp (MatrixFiber rank) 2 (domainMeasure U) →L[ℝ]
    Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  NonlinearChartRestriction.pullFrom w (image_measure_le w hw) 2 (by norm_num)

def gradientL : Lp (CoefficientFiber rank) 2 (domainMeasure U) →L[ℝ]
    Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  NonlinearChartDifferential.pullL w (image_measure_le w hw) 2 (by norm_num)

theorem valueL_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) :
    valueL w hw q =ᵐ[w.sourceMeasure] fun x => q (point w.chart x) :=
  NonlinearChartRestriction.pullFrom_ae w (image_measure_le w hw) 2 (by norm_num) q

theorem gradientL_ae (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    gradientL w hw D =ᵐ[w.sourceMeasure]
      fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x) (D (point w.chart x)) :=
  NonlinearChartDifferential.pullL_ae w (image_measure_le w hw) 2 (by norm_num) D

include hw in
theorem weakGradient_pull_raw (hU : IsOpen U)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hD : WeakGradient U q D) :
    WeakGradient w.U (fun x => q (point w.chart x))
      (fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x) (D (point w.chart x))) := by
  apply WeakGradientOpenLocalization.of_open_neighborhoods
  intro x hx
  have hy : w.chart x ∈ U := hw ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
  obtain ⟨v, hv, hxv, hvB⟩ := ChartLocalWindows.exists_window w (w.patch_source hx) isOpen_ball
    (mem_ball_self hr)
  let hμ : domainMeasure (ball (w.chart x) r) ≤ domainMeasure U :=
    Measure.restrict_mono_set volume hB
  let qB := NonlinearChartRestriction.restrictL hμ 2 q
  let DB := NonlinearChartRestriction.restrictL hμ 2 D
  have hqB : qB =ᵐ[domainMeasure (ball (w.chart x) r)] q :=
    NonlinearChartRestriction.restrictL_ae hμ 2 q
  have hDB : DB =ᵐ[domainMeasure (ball (w.chart x) r)] D :=
    NonlinearChartRestriction.restrictL_ae hμ 2 D
  have hweak : WeakGradient (ball (w.chart x) r) qB DB :=
    SmoothWeakGradient.weakGradient_congr (WeakGradientOpenLocalization.restrict hD hB)
      hqB.symm hDB.symm
  refine ⟨v.U, v.open_patch, hxv, ?_⟩
  apply SmoothWeakGradient.weakGradient_congr
    (NonlinearChartSobolev.weakGradient_pull_raw v hvB hr qB DB hweak)
  · filter_upwards [(NonlinearChartRestriction.quasiFrom v
      (NonlinearChartSobolev.image_measure_le v hvB)).ae hqB] with y hy
    simpa only [hv] using hy
  · filter_upwards [(NonlinearChartRestriction.quasiFrom v
      (NonlinearChartSobolev.image_measure_le v hvB)).ae hDB] with y hy
    simp only [hv]
    rw [hv] at hy
    exact congrArg (NonlinearChartDifferential.action (fderiv ℝ w.chart y)) hy

theorem weakGradient_pull (hU : IsOpen U)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hD : WeakGradient U q D) :
    WeakGradient w.U (valueL w hw q) (gradientL w hw D) :=
  SmoothWeakGradient.weakGradient_congr (weakGradient_pull_raw w hw hU q D hD)
    (valueL_ae w hw q).symm (gradientL_ae w hw D).symm

theorem norm_valueL_le (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) :
    ‖valueL w hw q‖ ≤ NonlinearChartLp.pullBound w 2 * ‖q‖ :=
  NonlinearChartRestriction.norm_pullFrom_le w (image_measure_le w hw) 2 (by norm_num) q

theorem norm_gradientL_le (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ‖gradientL w hw D‖ ≤
      (NonlinearChartDifferential.bound rank w * NonlinearChartLp.pullBound w 2) * ‖D‖ :=
  NonlinearChartDifferential.norm_pullL_le w (image_measure_le w hw) 2 (by norm_num) D

end
end YangMillsUniqueness.Spatial.OpenChartSobolev
