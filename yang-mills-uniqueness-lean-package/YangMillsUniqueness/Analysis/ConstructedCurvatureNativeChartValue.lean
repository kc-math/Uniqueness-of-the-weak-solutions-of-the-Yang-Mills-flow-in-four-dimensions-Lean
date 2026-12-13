import YangMillsUniqueness.Analysis.ConstructedCurvatureSmoothChart

/-! At positive times the SAME actual pulled curvature has the literal
two-Jacobian formula in the original native curvature representative. -/
namespace YangMillsUniqueness.ConstructedCurvatureNativeChartValue
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
  (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hImage : w.toWindow.image⊆ball b r)


theorem value_ae {t : ℝ} (ht : t∈Ioc 0 T) (i k : Fin 4) :
    ConstructedCurvatureSmoothChart.value O w hSmooth hImage t i k =ᵐ[w.sourceMeasure]
      fun y => principal (jacobian w y)
        ((O.node (projIcc 0 T hT.le t)).connection.curvature (NonlinearChartMeasure.point w.chart y)) i k := by
  have he := ConstructedCurvatureSmoothChart.tensor_value_at O w hSmooth hImage ht
  have hc := SmoothChartTwoFormCompatibility.tensor_ae w.U 2
    (ConstructedCurvatureSmoothChart.value O w hSmooth hImage t)
  rw [he] at hc
  have hp := CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w)
    (NonlinearChartSobolev.image_measure_le w.toWindow hImage) 2 (by norm_num)
      (O.node (projIcc 0 T hT.le t)).connection.curvature
  filter_upwards [hc,hp] with y hv hp
  exact (hv i k).symm.trans (congrArg (fun v : TensorFiber rank => v i k) hp)

end
end YangMillsUniqueness.ConstructedCurvatureNativeChartValue
