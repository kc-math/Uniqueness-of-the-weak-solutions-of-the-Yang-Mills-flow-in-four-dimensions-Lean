import YangMillsUniqueness.Gauge.ChartSobolevGauge
import YangMillsUniqueness.Analysis.ConstructedGaugeChart

/-!
# Spatial W1,2 and the same temporal generator in nonlinear charts

The actual constructed temporal gauge retains its spatial derivative,
first-order one-form relation and strong initial spatial trace. The same
raw normalized generator used by the weak time equation has its actual
spatial weak derivative in L2-time/L2-space, with a proved chart bound.
No spatial regularity, chart derivative or alternate generator is chosen.
-/

namespace YangMillsUniqueness.ConstructedGaugeChartSobolev
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment HilbertCurvature NonlinearChartMeasure
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable (w : Window) {rank : ℕ} {c : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank}
  {hT : 0 < T} (hw : w.image ⊆ ball c r)
  {A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))}
  {F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G c r T ρ hT A F S₀ W)

def sourceGauge (t : Icc (0 : ℝ) T) : Gauge.SobolevGroupGauge.Data G c r :=
  ⟨(O.node t).gauge, (O.node t).derivative, (O.node t).weak_gradient⟩

def gaugeDerivative (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  NonlinearChartSobolev.gradientL w hw (O.node t).derivative

theorem gaugeDerivative_ae (t : Icc (0 : ℝ) T) :
    gaugeDerivative w hw O t =ᵐ[w.sourceMeasure] fun x =>
      NonlinearChartDifferential.action (fderiv ℝ w.chart x) ((O.node t).derivative (point w.chart x)) :=
  NonlinearChartSobolev.gradientL_ae w hw (O.node t).derivative

theorem gauge_weakGradient (hr : 0 < r) (t : Icc (0 : ℝ) T) :
    WeakGradient w.U (ConstructedGaugeChart.gauge w O t) (gaugeDerivative w hw O t) :=
  SmoothWeakGradient.weakGradient_congr
    (NonlinearChartSobolev.weakGradient_pull w hw hr (O.node t).gauge.val (O.node t).derivative
      (O.node t).weak_gradient) (ConstructedGaugeChart.path_ae w hw O t) (EventuallyEq.refl _ _)

def physical (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  Gauge.ChartSobolevGauge.oneFormL w hw (O.node t).physical
def connectionTwo (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  Gauge.ChartSobolevGauge.oneFormL w hw (O.node t).connection.two
def connectionFour (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 w.sourceMeasure :=
  NonlinearChartDifferential.pullL w (ConstructedGaugeChart.image_measure_le w hw) 4 (by norm_num)
    (O.node t).connection.four

theorem connectionFour_compatible (t : Icc (0 : ℝ) T) :
    connectionFour w hw O t =ᵐ[w.sourceMeasure] connectionTwo w hw O t := by
  filter_upwards [NonlinearChartDifferential.pullL_ae w (ConstructedGaugeChart.image_measure_le w hw)
      4 (by norm_num) (O.node t).connection.four,
    Gauge.ChartSobolevGauge.oneFormL_ae w hw (O.node t).connection.two,
    ConstructedGaugeChart.ae_from w hw ((O.node t).connection.four_ae.trans (O.node t).connection.two_ae.symm)]
    with x h4 h2 he
  change connectionFour w hw O t x = _ at h4
  change connectionTwo w hw O t x = _ at h2
  rw [h4, h2, he]

theorem firstOrder_equation (t : Icc (0 : ℝ) T) :
    gaugeDerivative w hw O t =ᵐ[w.sourceMeasure] fun x =>
      GaugeGradientBound.firstOrder (ConstructedGaugeChart.gauge w O t x)
        (physical w hw O t x) (connectionTwo w hw O t x) := by
  have hsource : (O.node t).derivative =ᵐ[domainMeasure (ball c r)] fun x =>
      GaugeGradientBound.firstOrder ((O.node t).gauge.val x) ((O.node t).physical x) ((O.node t).connection.two x) := by
    filter_upwards [(O.node t).derivative_ae] with x hx
    ext i
    exact hx i
  filter_upwards [gaugeDerivative_ae w hw O t,
    Gauge.ChartSobolevGauge.oneFormL_ae w hw (O.node t).physical,
    Gauge.ChartSobolevGauge.oneFormL_ae w hw (O.node t).connection.two,
    ConstructedGaugeChart.ae_from w hw hsource,
    ConstructedGaugeChart.ae_from w hw (ConstructedCoulombPointwise.gauge_ae O t)]
    with x hd hA ha hrel hS
  change physical w hw O t x = _ at hA
  change connectionTwo w hw O t x = _ at ha
  rw [hd, hA, ha, hrel, Gauge.ChartSobolevGauge.action_firstOrder]
  rw [show ConstructedGaugeChart.gauge w O t x = (O.node t).gauge.val (point w.chart x) from hS]

theorem source_connectionTwo_continuous : Continuous (fun t : Icc (0 : ℝ) T => (O.node t).connection.two) := by
  have he (t : Icc (0 : ℝ) T) : FiniteMeasureLp.fourToTwo (domainMeasure (ball c r)) (O.node t).connection.four =
      (O.node t).connection.two :=
    Lp.ext ((FiniteMeasureLp.fourToTwo_ae _ _).trans
      ((O.node t).connection.four_ae.trans (O.node t).connection.two_ae.symm))
  simpa only [Function.comp_def, he] using (FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank)
    (domainMeasure (ball c r))).continuous.comp O.four_continuous

theorem source_derivative_continuous : Continuous (fun t : Icc (0 : ℝ) T => (O.node t).derivative) := by
  have hs : Continuous (fun t : Icc (0 : ℝ) T => (O.node t).orthogonal) :=
    (continuous_subtype_val.comp O.gauge_continuous).subtype_mk _
  rw [continuous_iff_continuousAt]
  intro t
  exact (OrthogonalCoefficientLimit.tendsto_action
    (OrthogonalCoefficientAction.continuous_transpose.continuousAt.tendsto.comp hs.continuousAt.tendsto)
    (tendsto_const_nhds (x := OrthogonalFirstOrderLimit.one))
    (source_connectionTwo_continuous O).continuousAt.tendsto).sub
    (OrthogonalCoefficientLimit.tendsto_action (tendsto_const_nhds (x := OrthogonalFirstOrderLimit.one))
      hs.continuousAt.tendsto O.physical_continuous.continuousAt.tendsto)

theorem gaugeDerivative_continuous : Continuous (gaugeDerivative w hw O) :=
  (NonlinearChartSobolev.gradientL w hw).continuous.comp (source_derivative_continuous O)

theorem gauge_strong_initial_trace :
    Tendsto (gaugeDerivative w hw O)
      (𝓝[{t : Icc (0 : ℝ) T | 0 < (t : ℝ)}] ⟨0, le_rfl, hT.le⟩)
      (𝓝 (gaugeDerivative w hw O ⟨0, le_rfl, hT.le⟩)) :=
  ((gaugeDerivative_continuous w hw O).tendsto _).mono_left inf_le_left

def generatorGradient : Lp (Lp (CoefficientFiber rank) 2 w.sourceMeasure) 2 (volume.restrict (Icc 0 T)) :=
  (NonlinearChartSobolev.gradientL w hw).compLpL 2 (volume.restrict (Icc 0 T)) O.temporal.spatial

theorem generatorGradient_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    generatorGradient w hw O t = NonlinearChartSobolev.gradientL w hw (O.temporal.spatial t) :=
  (NonlinearChartSobolev.gradientL w hw).coeFn_compLpL O.temporal.spatial

theorem generator_weakGradient (hr : 0 < r) : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    WeakGradient w.U (ConstructedGaugeChart.generator w O t) (generatorGradient w hw O t) := by
  have he := O.temporalGenerator_eq
  rw [restrict_Ioo_eq_restrict_Icc] at he
  filter_upwards [O.temporal.weak_spatial, he, generatorGradient_ae w hw O] with t hsp heq hd
  have hsource : WeakGradient (ball c r) (O.generator t) (O.temporal.spatial t) := by
    change WeakGradient (ball c r) (O.temporalGenerator t) (O.temporal.spatial t) at hsp
    rwa [heq] at hsp
  have hp := NonlinearChartSobolev.weakGradient_pull w hw hr (O.generator t) (O.temporal.spatial t) hsource
  rw [hd]
  apply SmoothWeakGradient.weakGradient_congr hp _ (EventuallyEq.refl _ _)
  exact (NonlinearChartSobolev.valueL_ae w hw (O.generator t)).trans
    (ConstructedGaugeChart.ae_from w hw (ConstructedCoulombPointwise.generator_ae O t).symm)

theorem norm_generatorGradient_le : ‖generatorGradient w hw O‖ ≤
    (2 * (NonlinearChartDifferential.bound rank w * NonlinearChartLp.pullBound w 2)) * ‖W‖ := by
  have hb : ‖generatorGradient w hw O‖ ≤
      (NonlinearChartDifferential.bound rank w * NonlinearChartLp.pullBound w 2) * ‖O.temporal.spatial‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [generatorGradient_ae w hw O] with t ht
    rw [ht]
    exact NonlinearChartSobolev.norm_gradientL_le w hw _
  exact hb.trans (by
    have h := mul_le_mul_of_nonneg_left O.norm_spatial_le
      (mul_nonneg (NonlinearChartDifferential.bound_nonneg (rank := rank) w)
        (show 0 ≤ NonlinearChartLp.pullBound w 2 from ENNReal.toReal_nonneg))
    convert h using 1
    ring)

end
end YangMillsUniqueness.ConstructedGaugeChartSobolev
