import YangMillsUniqueness.Analysis.ConstructedCurvatureSmoothChart
import YangMillsUniqueness.Analysis.ConstructedCurvatureLieFields

/-! The SAME chart-transported curvature has a genuine gauge-covariant
spatial gradient. It is constructed from its actual weak gradient and
the actual L4 connection/curvature bracket. Proper Lie membership and
strong measurability are derived; no gradient time norm is assumed. -/

namespace YangMillsUniqueness.ConstructedCurvatureChartCovariant
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_window (w : Window2) : IsFiniteMeasure (domainMeasure w.U) := w.toWindow.source_finite
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hw : w.toWindow.image⊆ball b r)

def connectionTwo (t : ℝ) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  ConstructedGaugeChartSobolev.connectionTwo w.toWindow hw O (projIcc 0 T hT.le t)

def connectionFour (t : ℝ) : Lp (CoefficientFiber rank) 4 w.sourceMeasure :=
  ConstructedGaugeChartSobolev.connectionFour w.toWindow hw O (projIcc 0 T hT.le t)

def covariant (t : ℝ) (i k : Fin 4) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hw t i k+
    WeakNeumannSolver.bracketL w.sourceMeasure (connectionFour O w hw t)
      (ConstructedCurvatureSmoothChart.critical O hpositive hr w hSmooth hw t i k)

theorem covariant_ae (t : ℝ) (i k : Fin 4) : covariant O hpositive hr w hSmooth hw t i k =ᵐ[w.sourceMeasure]
    fun y => ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hw t i k y+
      WeakNeumannSolver.coefficientBracket (connectionTwo O w hw t y) (ConstructedCurvatureSmoothChart.value O w hSmooth hw t i k y) := by
  filter_upwards [Lp.coeFn_add (ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hw t i k)
      (WeakNeumannSolver.bracketL w.sourceMeasure (connectionFour O w hw t)
        (ConstructedCurvatureSmoothChart.critical O hpositive hr w hSmooth hw t i k)),
    WeakNeumannSolver.bracketL_ae w.sourceMeasure (connectionFour O w hw t)
      (ConstructedCurvatureSmoothChart.critical O hpositive hr w hSmooth hw t i k),
    ConstructedGaugeChartSobolev.connectionFour_compatible w.toWindow hw O (projIcc 0 T hT.le t),
    ConstructedCurvatureSmoothChart.critical_compatible O hpositive hr w hSmooth hw t i k] with y he hb ha hF
  change covariant O hpositive hr w hSmooth hw t i k y=_ at he
  change connectionFour O w hw t y=connectionTwo O w hw t y at ha
  rw [he]
  change ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hw t i k y+
    WeakNeumannSolver.bracketL w.sourceMeasure (connectionFour O w hw t)
      (ConstructedCurvatureSmoothChart.critical O hpositive hr w hSmooth hw t i k) y=_
  rw [hb,ha,hF]

theorem hasCovariantGradient (t : ℝ) (i k : Fin 4) : WeakCovariantGauge.HasCovariantGradient w.U
    (connectionTwo O w hw t) (ConstructedCurvatureSmoothChart.value O w hSmooth hw t i k)
      (covariant O hpositive hr w hSmooth hw t i k) := by
  apply SmoothWeakGradient.weakGradient_congr
    (ConstructedCurvatureSmoothChart.weakGradient O hpositive hr w hSmooth hw t i k) (Filter.EventuallyEq.refl _ _)
  filter_upwards [covariant_ae O hpositive hr w hSmooth hw t i k] with y he
  rw [he,add_sub_cancel_right]

theorem connectionFour_stronglyMeasurable : StronglyMeasurable (connectionFour O w hw) := by
  have ha := (O.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).stronglyMeasurable
  exact (NonlinearChartDifferential.pullL w.toWindow (ConstructedGaugeChart.image_measure_le w.toWindow hw)
    4 (by norm_num)).continuous.comp_stronglyMeasurable ha

theorem stronglyMeasurable_covariant (i k : Fin 4) : StronglyMeasurable (fun t => covariant O hpositive hr w hSmooth hw t i k) :=
  (ConstructedCurvatureSmoothChart.gradient_stronglyMeasurable O hpositive hr w hSmooth hw i k).add
    (SpatialCriticalPathMeasurability.stronglyMeasurable_bilinear (WeakNeumannSolver.bracketL w.sourceMeasure)
      (connectionFour_stronglyMeasurable O w hw)
      (ConstructedCurvatureSmoothChart.critical_stronglyMeasurable O hpositive hr w hSmooth hw i k))

theorem norm_covariant_le (t : ℝ) (i k : Fin 4) : ‖covariant O hpositive hr w hSmooth hw t i k‖≤
    ‖ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hw t i k‖+
      2*‖connectionFour O w hw t‖*‖ConstructedCurvatureSmoothChart.critical O hpositive hr w hSmooth hw t i k‖ :=
  (norm_add_le _ _).trans (add_le_add_right (WeakNeumannSolver.norm_bracketL_le w.sourceMeasure _ _) _)

theorem connectionTwo_mem (t : ℝ) : ∀ᵐ y ∂w.sourceMeasure,∀ j,connectionTwo O w hw t y j∈G.lie :=
  ChartSobolevGauge.oneFormL_mem_lie w.toWindow hw _ (ConstructedCurvatureLieFields.connection_mem O t)

theorem connectionFour_mem (t : ℝ) : ∀ᵐ y ∂w.sourceMeasure,∀ j,connectionFour O w hw t y j∈G.lie := by
  filter_upwards [connectionTwo_mem O w hw t,
    ConstructedGaugeChartSobolev.connectionFour_compatible w.toWindow hw O (projIcc 0 T hT.le t)] with y hl he
  change connectionFour O w hw t y=connectionTwo O w hw t y at he
  rwa [he]

theorem value_skew (t : ℝ) : ∀ᵐ y ∂w.sourceMeasure,∀ i k,
    ConstructedCurvatureSmoothChart.value O w hSmooth hw t i k y=
      -ConstructedCurvatureSmoothChart.value O w hSmooth hw t k i y := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k =>
      Lp.ext_iff.mp (ConstructedCurvatureSmoothChart.value_skew O w hSmooth hw t i k))),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => Lp.coeFn_neg (ConstructedCurvatureSmoothChart.value O w hSmooth hw t k i)))]
      with y he hn
  exact fun i k => (he i k).trans (hn i k)

include hr in
theorem value_mem (t : ℝ) (i k : Fin 4) : ∀ᵐ y ∂w.sourceMeasure,
    ConstructedCurvatureSmoothChart.value O w hSmooth hw t i k y∈G.lie := by
  have hs : ∀ᵐ x ∂domainMeasure (ball b r),∀ a l,ConstructedCompactCurvatureHodge.values O t a l x∈G.lie :=
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun l => ConstructedCurvatureLieFields.value_mem O hr a l t))
  filter_upwards [SmoothChartTwoFormH1.values_ae w hSmooth hw 2 (by norm_num) (ConstructedCompactCurvatureHodge.values O t) i k,
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae hs] with y he hl
  change ConstructedCurvatureSmoothChart.value O w hSmooth hw t i k y=_ at he
  rw [he]
  exact G.lie.sum_mem (fun z _ => G.lie.smul_mem _ (hl z.1 z.2))

theorem gradient_mem (t : ℝ) (i k : Fin 4) : ∀ᵐ y ∂w.sourceMeasure,∀ j,
    ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hw t i k y j∈G.lie :=
  WeakGradientLie.gradient_mem G w.U w.open_patch _ _ (value_mem O hr w hSmooth hw t i k)
    (ConstructedCurvatureSmoothChart.weakGradient O hpositive hr w hSmooth hw t i k)

theorem covariant_mem (t : ℝ) (i k : Fin 4) : ∀ᵐ y ∂w.sourceMeasure,∀ j,
    covariant O hpositive hr w hSmooth hw t i k y j∈G.lie :=
  WeakGradientLie.covariant_mem G w.U w.open_patch (connectionFour O w hw t)
    (ConstructedCurvatureSmoothChart.value O w hSmooth hw t i k)
    (ConstructedCurvatureSmoothChart.critical O hpositive hr w hSmooth hw t i k)
    (ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hw t i k)
    (connectionFour_mem O w hw t) (value_mem O hr w hSmooth hw t i k)
    (ConstructedCurvatureSmoothChart.critical_compatible O hpositive hr w hSmooth hw t i k)
    (ConstructedCurvatureSmoothChart.weakGradient O hpositive hr w hSmooth hw t i k)

end
end YangMillsUniqueness.ConstructedCurvatureChartCovariant
