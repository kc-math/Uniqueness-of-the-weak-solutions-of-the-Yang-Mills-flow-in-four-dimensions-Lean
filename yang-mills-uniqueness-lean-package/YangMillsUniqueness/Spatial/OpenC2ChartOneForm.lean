import YangMillsUniqueness.Spatial.BallOneFormChartRaw
import YangMillsUniqueness.Spatial.OpenChartSobolev

/-!
# C2 spatial transport of the complete H1 graph on arbitrary open sets

The actual pullback of a one-form has the Jacobian value term and both
the two-Jacobian and Hessian derivative terms. Local ball identities
patch on general overlaps. All maps on the completed graph are bounded.
-/

namespace YangMillsUniqueness.Spatial.OpenC2ChartOneForm
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance (w : Window2) : IsFiniteMeasure (domainMeasure w.U) := w.toWindow.source_finite
variable {rank : ℕ} (w : Window2) {U : Set Domain} (hw : w.toWindow.image ⊆ U)

def valueL : Lp (CoefficientFiber rank) 2 (domainMeasure U) →L[ℝ] Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  NonlinearChartDifferential.pullL w.toWindow (OpenChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)
def principalPull : Lp (TensorFiber rank) 2 (domainMeasure U) →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.pullL w.toWindow (principalField w) (principalField_continuousOn w)
    (OpenChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)
def lowerPull : Lp (CoefficientFiber rank) 2 (domainMeasure U) →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.pullL w.toWindow (lowerField w) (lowerField_continuousOn w)
    (OpenChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)
def gradient (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (D : Lp (TensorFiber rank) 2 (domainMeasure U)) : Lp (TensorFiber rank) 2 w.sourceMeasure :=
  principalPull w hw D + lowerPull w hw A

theorem valueL_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    valueL w hw A =ᵐ[w.sourceMeasure]
      fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x) (A (point w.chart x)) :=
  NonlinearChartDifferential.pullL_ae w.toWindow (OpenChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) A
theorem gradient_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (D : Lp (TensorFiber rank) 2 (domainMeasure U)) :
    gradient w hw A D =ᵐ[w.sourceMeasure] fun x =>
      principal (jacobian w x) (D (point w.chart x)) + lower (hessian w x) (A (point w.chart x)) := by
  filter_upwards [Lp.coeFn_add (principalPull w hw D) (lowerPull w hw A),
    CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w)
      (OpenChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) D,
    CompactChartOperator.pullL_ae w.toWindow (lowerField w) (lowerField_continuousOn w)
      (OpenChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) A] with x hs hp hl
  change gradient w hw A D x = _ at hs
  change principalPull w hw D x = _ at hp
  change lowerPull w hw A x = _ at hl
  rw [hs]
  change principalPull w hw D x + lowerPull w hw A x = _
  rw [hp, hl]
  rfl

include hw in
theorem weakGradient_raw (hU : IsOpen U)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (D : Lp (TensorFiber rank) 2 (domainMeasure U))
    (hD : ∀ a, WeakGradient U (fun x => A x a) (fun x => D x a)) (i : Fin 4) :
    WeakGradient w.U
      (fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x) (A (point w.chart x)) i)
      (fun x => (principal (jacobian w x) (D (point w.chart x)) +
        lower (hessian w x) (A (point w.chart x))) i) := by
  apply WeakGradientOpenLocalization.of_open_neighborhoods
  intro x hx
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hw ⟨x, hx, rfl⟩))
  obtain ⟨v, hv, hxv, hvB⟩ := ChartLocalWindows.exists_window w.toWindow (w.patch_source hx)
    isOpen_ball (mem_ball_self hr)
  let v2 : Window2 := { v with smooth_two := by simpa only [hv] using w.smooth_two }
  have hvc : v2.chart = w.chart := hv
  let hμ : domainMeasure (ball (w.chart x) r) ≤ domainMeasure U := Measure.restrict_mono_set volume hB
  let AB := NonlinearChartRestriction.restrictL hμ 2 A
  let DB := NonlinearChartRestriction.restrictL hμ 2 D
  have hAB : AB =ᵐ[domainMeasure (ball (w.chart x) r)] A := NonlinearChartRestriction.restrictL_ae hμ 2 A
  have hDB : DB =ᵐ[domainMeasure (ball (w.chart x) r)] D := NonlinearChartRestriction.restrictL_ae hμ 2 D
  have hweak (a : Fin 4) : WeakGradient (ball (w.chart x) r) (fun y => AB y a) (fun y => DB y a) := by
    apply SmoothWeakGradient.weakGradient_congr (WeakGradientOpenLocalization.restrict (hD a) hB)
    · filter_upwards [hAB] with y hy
      exact congrArg (fun z : CoefficientFiber rank => z a) hy.symm
    · filter_upwards [hDB] with y hy
      exact congrArg (fun z : TensorFiber rank => z a) hy.symm
  refine ⟨v.U, v.open_patch, hxv, ?_⟩
  apply SmoothWeakGradient.weakGradient_congr (BallOneFormChartRaw.weakGradient_raw v2 hvB hr AB DB hweak i)
  · filter_upwards [(NonlinearChartRestriction.quasiFrom v
      (NonlinearChartSobolev.image_measure_le v hvB)).ae hAB] with y hy
    change AB (point v2.chart y) = A (point v2.chart y) at hy
    simpa only [hvc] using congrArg
      (fun z : CoefficientFiber rank => NonlinearChartDifferential.action (fderiv ℝ v2.chart y) z i) hy
  · filter_upwards [(NonlinearChartRestriction.quasiFrom v
      (NonlinearChartSobolev.image_measure_le v hvB)).ae hAB,
      (NonlinearChartRestriction.quasiFrom v (NonlinearChartSobolev.image_measure_le v hvB)).ae hDB] with y ha hd
    change AB (point v2.chart y) = A (point v2.chart y) at ha
    change DB (point v2.chart y) = D (point v2.chart y) at hd
    have he := congrArg (fun z : TensorFiber rank => z i)
      (congrArg₂ (fun d a => principal (jacobian v2 y) d + lower (hessian v2 y) a) hd ha)
    have hj : C2ChartCoefficients.jacobian v2 = C2ChartCoefficients.jacobian w := by
      unfold C2ChartCoefficients.jacobian
      rw [hvc]
    have hh : hessian v2 = hessian w := by
      unfold hessian
      rw [hj]
    rw [hj, hh, hvc] at he
    simpa only [hj, hh, hvc] using he

variable [IsFiniteMeasure (domainMeasure U)]

def derivativeL : OneFormH1Space.Space (rank := rank) U →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  (principalPull w hw).comp (OneFormH1Space.derivative U) + (lowerPull w hw).comp (OneFormH1Space.value U)

theorem weakGradient (hU : IsOpen U) (z : OneFormH1Space.Space (rank := rank) U) (i : Fin 4) :
    WeakGradient w.U (WeakSobolevClosed.coefficientProjection w.U i (valueL w hw (OneFormH1Space.value U z)))
      (OneFormH1Space.row w.U i (derivativeL w hw z)) := by
  apply (OneFormWeakComponents.weakGradient_iff w.U _ _ i).mpr
  apply SmoothWeakGradient.weakGradient_congr
    (weakGradient_raw w hw hU (OneFormH1Space.value U z) (OneFormH1Space.derivative U z)
      (OneFormWeakComponents.weakGradient U z) i)
  · filter_upwards [valueL_ae w hw (OneFormH1Space.value U z)] with x hx
    exact congrArg (fun v : CoefficientFiber rank => v i) hx.symm
  · filter_upwards [gradient_ae w hw (OneFormH1Space.value U z) (OneFormH1Space.derivative U z)] with x hx
    exact congrArg (fun v : TensorFiber rank => v i) hx.symm

def ambientL : OneFormH1Space.Space (rank := rank) U →L[ℝ] OneFormH1Space.Ambient (rank := rank) w.U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((valueL w hw).comp (OneFormH1Space.value U)).prod (derivativeL w hw))
def map (hU : IsOpen U) : OneFormH1Space.Space (rank := rank) U →L[ℝ] OneFormH1Space.Space (rank := rank) w.U :=
  (ambientL w hw).codRestrict (OneFormH1Space.graph w.U)
    (fun z => (OneFormH1Space.mem_graph_iff w.U _).mpr (weakGradient w hw hU z))

theorem value_map (hU : IsOpen U) (z : OneFormH1Space.Space (rank := rank) U) :
    OneFormH1Space.value w.U (map w hw hU z) = valueL w hw (OneFormH1Space.value U z) := rfl
theorem derivative_map (hU : IsOpen U) (z : OneFormH1Space.Space (rank := rank) U) :
    OneFormH1Space.derivative w.U (map w hw hU z) = derivativeL w hw z := rfl

end
end YangMillsUniqueness.Spatial.OpenC2ChartOneForm
