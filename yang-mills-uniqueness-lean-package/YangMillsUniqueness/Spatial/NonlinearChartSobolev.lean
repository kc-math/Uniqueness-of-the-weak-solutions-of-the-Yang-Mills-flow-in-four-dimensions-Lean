import YangMillsUniqueness.Spatial.NonlinearChartDifferential
import YangMillsUniqueness.Spatial.LocalSmoothWeakGradient
import YangMillsUniqueness.Spatial.WeakBallTrace

/-!
# Actual W1,2 chart transport of rough matrix fields

Full-ball smooth graph approximation is transported through actual
bounded linear composition and Jacobian-action maps. The local C1
integration-by-parts theorem gives each approximant's weak derivative.
Strong closure then proves the chain rule for the original rough field.
Neither a smooth chart extension nor a Sobolev chain rule is an input.
-/

namespace YangMillsUniqueness.Spatial.NonlinearChartSobolev
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment NonlinearChartMeasure BallPoincare
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (w : Window) {c : Domain} {r : ℝ} (hw : w.image ⊆ ball c r)

include hw in
theorem image_measure_le : w.targetMeasure ≤ domainMeasure (ball c r) :=
  Measure.restrict_mono_set volume hw

def valueL : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
    Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  NonlinearChartRestriction.pullFrom w (image_measure_le w hw) 2 (by norm_num)

def gradientL : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
    Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  NonlinearChartDifferential.pullL w (image_measure_le w hw) 2 (by norm_num)

theorem valueL_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    valueL w hw q =ᵐ[w.sourceMeasure] fun x => q (point w.chart x) :=
  NonlinearChartRestriction.pullFrom_ae w (image_measure_le w hw) 2 (by norm_num) q

theorem gradientL_ae (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    gradientL w hw D =ᵐ[w.sourceMeasure]
      fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x) (D (point w.chart x)) :=
  NonlinearChartDifferential.pullL_ae w (image_measure_le w hw) 2 (by norm_num) D

theorem norm_valueL_le (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    ‖valueL w hw q‖ ≤ NonlinearChartLp.pullBound w 2 * ‖q‖ :=
  NonlinearChartRestriction.norm_pullFrom_le w (image_measure_le w hw) 2 (by norm_num) q

theorem norm_gradientL_le (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ‖gradientL w hw D‖ ≤
      (NonlinearChartDifferential.bound rank w * NonlinearChartLp.pullBound w 2) * ‖D‖ :=
  NonlinearChartDifferential.norm_pullL_le w (image_measure_le w hw) 2 (by norm_num) D

theorem coordinateGradient_comp {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f)
    {x : Domain} (hx : x ∈ w.U) :
    coordinateGradient (fun y => f (w.chart y)) x =
      NonlinearChartDifferential.action (fderiv ℝ w.chart x) (coordinateGradient f (w.chart x)) := by
  ext i
  rw [SmoothWeakGradient.coordinateGradient_apply]
  change fderiv ℝ (f ∘ w.chart) x (EuclideanSpace.single i 1) = _
  rw [fderiv_comp x (hf.differentiable (by simp) _) (w.differentiable (w.patch_source hx)),
    ContinuousLinearMap.comp_apply]
  exact (NonlinearChartDifferential.action_coordinateGradient _ _ _ _).symm

theorem weakGradient_smooth_pull {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : q =ᵐ[domainMeasure (ball c r)] f)
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient f) :
    WeakGradient w.U (valueL w hw q) (gradientL w hw D) := by
  have hlocal : ContDiffOn ℝ 1 (fun x => f (w.chart x)) w.U :=
    (hf.comp_contDiffOn w.smooth).mono w.patch_source
  apply SmoothWeakGradient.weakGradient_congr
    (LocalSmoothWeakGradient.weakGradient_coordinateGradient_on w.open_patch hlocal)
  · filter_upwards [valueL_ae w hw q,
      (NonlinearChartRestriction.quasiFrom w (image_measure_le w hw)).ae hq,
      ae_restrict_mem w.open_patch.measurableSet] with x hp hqx hx
    rw [hp, hqx, point_eq _ (w.patch_source hx)]
  · filter_upwards [gradientL_ae w hw D,
      (NonlinearChartRestriction.quasiFrom w (image_measure_le w hw)).ae hD,
      ae_restrict_mem w.open_patch.measurableSet] with x hp hDx hx
    rw [hp, hDx, point_eq _ (w.patch_source hx)]
    exact coordinateGradient_comp w hf hx

/-- The actual weak spatial chart chain rule for an arbitrary rough
matrix W1,2 pair on a positive-radius source ball. -/
theorem weakGradient_pull (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) q D) :
    WeakGradient w.U (valueL w hw q) (gradientL w hw D) := by
  letI : IsFiniteMeasure (domainMeasure w.U) := w.source_finite
  obtain ⟨B⟩ := WeakBallTrace.nonempty_smoothApproximation c hr q D hD
  apply WeakSobolevClosed.weakGradient_of_L2_tendsto w.U
    (fun n => valueL w hw (B.value n)) (fun n => gradientL w hw (B.gradient n))
  · intro n
    exact weakGradient_smooth_pull w hw ((B.smooth n).of_le (by simp))
      (B.value n) (B.gradient n) (B.value_ae n) (B.gradient_ae n)
  · exact ((valueL w hw).continuous.tendsto q).comp B.value_tendsto
  · exact ((gradientL w hw).continuous.tendsto D).comp B.gradient_tendsto

include hw in
theorem weakGradient_pull_raw (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) q D) :
    WeakGradient w.U (fun x => q (point w.chart x))
      (fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x) (D (point w.chart x))) :=
  SmoothWeakGradient.weakGradient_congr (weakGradient_pull w hw hr q D hD)
    (valueL_ae w hw q) (gradientL_ae w hw D)

theorem sobolevTest_pull (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) q D) :
    SobolevTest w.U (valueL w hw q) (gradientL w hw D) :=
  ⟨Lp.memLp _, Lp.memLp _, weakGradient_pull w hw hr q D hD⟩

end
end YangMillsUniqueness.Spatial.NonlinearChartSobolev
