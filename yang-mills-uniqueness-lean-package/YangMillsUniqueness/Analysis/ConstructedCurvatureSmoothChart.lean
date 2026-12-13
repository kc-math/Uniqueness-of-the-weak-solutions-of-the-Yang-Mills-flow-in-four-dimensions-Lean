import YangMillsUniqueness.Spatial.SmoothChartTwoFormCompatibility
import YangMillsUniqueness.Analysis.ConstructedCompactCurvatureHodge
import YangMillsUniqueness.Analysis.ConstructedConnectionC2Chart

/-! The SAME constructed temporal curvature has genuine H1 two-form
transport through each actual smooth chart window. Its weak derivatives
retain the chart Hessians, are strongly measurable, and its genuine L4
representative is the same transported field. At positive times its full
tensor is exactly the already constructed curvature of the SAME pulled
connection. No time derivative-norm bound is inferred. -/

namespace YangMillsUniqueness.ConstructedCurvatureSmoothChart
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

def value (t : ℝ) (i k : Fin 4) : Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  SmoothChartTwoFormH1.values w hSmooth hImage 2 (by norm_num) (ConstructedCompactCurvatureHodge.values O t) i k

def gradient (t : ℝ) (i k : Fin 4) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  SmoothChartTwoFormH1.derivatives w hSmooth hImage (ConstructedCompactCurvatureHodge.values O t)
    (ConstructedCompactCurvatureHodge.gradients O hpositive hr t) i k

def critical (t : ℝ) (i k : Fin 4) : Lp (MatrixFiber rank) 4 w.sourceMeasure :=
  SmoothChartTwoFormH1.values w hSmooth hImage 4 (by norm_num)
    (fun a b => ConstructedCurvatureGradientFields.critical O hpositive hr a b t) i k

theorem weakGradient (t : ℝ) (i k : Fin 4) :
    WeakGradient w.U (value O w hSmooth hImage t i k) (gradient O hpositive hr w hSmooth hImage t i k) :=
  SmoothChartTwoFormH1.weakGradient w hSmooth hImage hr _ _
    (fun a b => ConstructedCurvatureGradientFields.gradient_weak O hpositive hr a b t) i k

theorem value_stronglyMeasurable (i k : Fin 4) : StronglyMeasurable (fun t => value O w hSmooth hImage t i k) := by
  change StronglyMeasurable (fun t => ∑ z : SmoothChartTwoFormH1.Pair,
    SmoothChartTwoFormH1.component w hSmooth hImage 2 (by norm_num) i k z.1 z.2
      (ConstructedCurvatureGradientFields.value O z.1 z.2 t))
  apply Finset.stronglyMeasurable_fun_sum
  intro z _
  exact (SmoothChartTwoFormH1.component w hSmooth hImage 2 (by norm_num) i k z.1 z.2).continuous.comp_stronglyMeasurable
    (ConstructedCurvatureGradientFields.value_stronglyMeasurable O z.1 z.2)

theorem gradient_stronglyMeasurable (i k : Fin 4) :
    StronglyMeasurable (fun t => gradient O hpositive hr w hSmooth hImage t i k) := by
  letI : IsFiniteMeasure (domainMeasure w.U) := w.toWindow.source_finite
  exact UnboundedSpatialGradientMeasurability.stronglyMeasurable_gradient w.open_patch
    (fun t => value O w hSmooth hImage t i k) (value_stronglyMeasurable O w hSmooth hImage i k)
    (fun t => gradient O hpositive hr w hSmooth hImage t i k) (fun t => weakGradient O hpositive hr w hSmooth hImage t i k)

theorem critical_stronglyMeasurable (i k : Fin 4) :
    StronglyMeasurable (fun t => critical O hpositive hr w hSmooth hImage t i k) := by
  change StronglyMeasurable (fun t => ∑ z : SmoothChartTwoFormH1.Pair,
    SmoothChartTwoFormH1.component w hSmooth hImage 4 (by norm_num) i k z.1 z.2
      (ConstructedCurvatureGradientFields.critical O hpositive hr z.1 z.2 t))
  apply Finset.stronglyMeasurable_fun_sum
  intro z _
  exact (SmoothChartTwoFormH1.component w hSmooth hImage 4 (by norm_num) i k z.1 z.2).continuous.comp_stronglyMeasurable
    (ConstructedCurvatureGradientFields.critical_stronglyMeasurable O hpositive hr z.1 z.2)

theorem critical_compatible (t : ℝ) (i k : Fin 4) :
    critical O hpositive hr w hSmooth hImage t i k =ᵐ[w.sourceMeasure] value O w hSmooth hImage t i k :=
  SmoothChartTwoFormCompatibility.critical_compatible w hSmooth hImage _ _
    (fun a b => ConstructedCurvatureGradientFields.critical_ae O hpositive hr a b t) i k

theorem value_skew (t : ℝ) (i k : Fin 4) : value O w hSmooth hImage t i k=-(value O w hSmooth hImage t k i) :=
  SmoothChartTwoFormCompatibility.values_skew w hSmooth hImage 2 (by norm_num) _
    (ConstructedCompactCurvatureHodge.values_skew O t) i k

theorem source_tensor_at {t : ℝ} (ht : t∈Ioc 0 T) :
    SmoothChartTwoFormCompatibility.tensor (ball b r) 2 (ConstructedCompactCurvatureHodge.values O t)=
      (O.node (projIcc 0 T hT.le t)).connection.curvature := by
  have hv (a k : Fin 4) : ConstructedCompactCurvatureHodge.values O t a k =ᵐ[domainMeasure (ball b r)]
      fun x => (O.node (projIcc 0 T hT.le t)).connection.curvature x a k := by
    dsimp only [ConstructedCompactCurvatureHodge.values]
    rw [ConstructedCurvatureGradientFields.value_at O ht]
    exact ConstructedPositiveCurvatureRegularity.component_ae O a k t
  apply Lp.ext
  filter_upwards [SmoothChartTwoFormCompatibility.tensor_ae (ball b r) 2 (ConstructedCompactCurvatureHodge.values O t),
    ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (hv a))] with x ht hv
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro b
  rw [ht a b,hv a b]

theorem tensor_value_at {t : ℝ} (ht : t∈Ioc 0 T) :
    SmoothChartTwoFormCompatibility.tensor w.U 2 (value O w hSmooth hImage t)=
      ConstructedConnectionC2Chart.curvature w hImage O (projIcc 0 T hT.le t) := by
  change SmoothChartTwoFormCompatibility.tensor w.U 2
    (SmoothChartTwoFormH1.values w hSmooth hImage 2 (by norm_num) (ConstructedCompactCurvatureHodge.values O t))=_
  rw [SmoothChartTwoFormCompatibility.tensor_values_eq,SmoothChartTwoFormCompatibility.nativePull_two,source_tensor_at O ht]
  rfl

include hr in
theorem weakCurvature_at {t : ℝ} (ht : t∈Ioc 0 T) :
    WeakExterior.WeakCurvature w.U
      (ConstructedGaugeChartSobolev.connectionTwo w.toWindow hImage O (projIcc 0 T hT.le t))
      (SmoothChartTwoFormCompatibility.tensor w.U 2 (value O w hSmooth hImage t)) := by
  rw [tensor_value_at O w hSmooth hImage ht]
  exact ConstructedConnectionC2Chart.weakCurvature w hImage O hr _

theorem gradient_explicit (t : ℝ) (i k : Fin 4) : gradient O hpositive hr w hSmooth hImage t i k =ᵐ[w.sourceMeasure]
    fun y => WithLp.toLp 2 (fun j : Fin 4 => ∑ z : SmoothChartTwoFormH1.Pair,
      ((hessian w y i j z.1*jacobian w y k z.2+jacobian w y i z.1*hessian w y k j z.2) •
        ConstructedCurvatureGradientFields.value O z.1 z.2 t (NonlinearChartMeasure.point w.chart y)+
      ∑ d : Fin 4,(jacobian w y i z.1*jacobian w y k z.2*jacobian w y j d) •
        ConstructedCurvatureGradientFields.gradient O hpositive hr z.1 z.2 t (NonlinearChartMeasure.point w.chart y) d)) :=
  SmoothChartTwoFormCompatibility.derivatives_explicit w hSmooth hImage _ _ i k

end
end YangMillsUniqueness.ConstructedCurvatureSmoothChart
