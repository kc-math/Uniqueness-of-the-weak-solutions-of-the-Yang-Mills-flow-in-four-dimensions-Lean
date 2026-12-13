import YangMillsUniqueness.Geometry.NormalizedWindowTwoFormFlux

/-! The metric flux of the SAME constructed temporal curvature on an
actual normalized window. It has genuine weak spatial derivatives and
the exact two-form Piola law. Strong measurability does not assert a
time-integrated derivative estimate or a curvature-energy time identity. -/

namespace YangMillsUniqueness.Geometry.ConstructedNormalizedCurvatureFlux
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open NormalizedTransitionMetric
open scoped Bundle ContDiff Topology Matrix ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
  (d : NormalizedChartTransitionWindow.Data p q b r)

def curvature (t : ℝ) (i k : Fin 4) : Lp (MatrixFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure :=
  ConstructedCurvatureSmoothChart.value O (NormalizedChartTransitionWindow.window d)
    (NormalizedChartTransitionWindow.window_smooth d) (NormalizedChartTransitionWindow.window_image d) t i k

def curvatureGradient (t : ℝ) (i k : Fin 4) :
    Lp (CoefficientFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure :=
  ConstructedCurvatureSmoothChart.gradient O hpositive hr (NormalizedChartTransitionWindow.window d)
    (NormalizedChartTransitionWindow.window_smooth d) (NormalizedChartTransitionWindow.window_image d) t i k

def flux (t : ℝ) (j l : Fin 4) : Lp (MatrixFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure :=
  NormalizedWindowTwoFormFlux.flux d (curvature O d t) j l

def gradient (t : ℝ) (j l : Fin 4) : Lp (CoefficientFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure :=
  NormalizedWindowTwoFormFlux.fluxGradient d (curvature O d t) (curvatureGradient O hpositive hr d t) j l

theorem weakGradient (t : ℝ) (j l : Fin 4) :
    WeakGradient (NormalizedChartTransitionWindow.window d).U (flux O d t j l) (gradient O hpositive hr d t j l) :=
  NormalizedWindowTwoFormFlux.weakGradient d _ _
    (fun i k => NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t i k) j l

theorem flux_stronglyMeasurable (j l : Fin 4) : StronglyMeasurable (fun t => flux O d t j l) :=
  NormalizedWindowTwoFormFlux.stronglyMeasurable_flux d (curvature O d)
    (ConstructedCurvatureSmoothChart.value_stronglyMeasurable O (NormalizedChartTransitionWindow.window d)
      (NormalizedChartTransitionWindow.window_smooth d) (NormalizedChartTransitionWindow.window_image d)) j l

theorem gradient_stronglyMeasurable (j l : Fin 4) :
    StronglyMeasurable (fun t => gradient O hpositive hr d t j l) := by
  letI : IsFiniteMeasure (domainMeasure (NormalizedChartTransitionWindow.window d).U) :=
    (NormalizedChartTransitionWindow.window d).toWindow.source_finite
  exact UnboundedSpatialGradientMeasurability.stronglyMeasurable_gradient
    (NormalizedChartTransitionWindow.window d).open_patch (fun t => flux O d t j l)
    (flux_stronglyMeasurable O d j l) (fun t => gradient O hpositive hr d t j l)
    (fun t => weakGradient O hpositive hr d t j l)

theorem flux_chart (t : ℝ) (j l : Fin 4) :
    flux O d t j l =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure] fun y =>
      |(jacobianMatrix p q y).det| • TwoFormPiolaAlgebra.action (jacobianMatrix p q y)⁻¹
        (TwoFormPiolaAlgebra.flux (ManifoldTangentMetric.metric p ((NormalizedChartTransitionWindow.window d).chart y))
          (fun a k => ConstructedCompactCurvatureHodge.values O t a k
            (NonlinearChartMeasure.point (NormalizedChartTransitionWindow.window d).chart y))) j l :=
  NormalizedWindowTwoFormFlux.flux_chart d (ConstructedCompactCurvatureHodge.values O t) j l

theorem flux_of_same_connection {t : ℝ} (ht : t∈Ioc 0 T) (j l : Fin 4) :
    flux O d t j l =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure] fun y =>
      TwoFormPiolaAlgebra.flux (NormalizedChartMetric.metric q y)
        (fun a k => ConstructedConnectionC2Chart.curvature (NormalizedChartTransitionWindow.window d)
          (NormalizedChartTransitionWindow.window_image d) O (projIcc 0 T hT.le t) y a k) j l := by
  have he := ConstructedCurvatureSmoothChart.tensor_value_at O (NormalizedChartTransitionWindow.window d)
    (NormalizedChartTransitionWindow.window_smooth d) (NormalizedChartTransitionWindow.window_image d) ht
  change SmoothChartTwoFormCompatibility.tensor (NormalizedChartTransitionWindow.window d).U 2 (curvature O d t)=_ at he
  have hc := SmoothChartTwoFormCompatibility.tensor_ae (NormalizedChartTransitionWindow.window d).U 2 (curvature O d t)
  rw [he] at hc
  filter_upwards [NormalizedWindowTwoFormFlux.flux_ae d (curvature O d t) j l,hc] with y hf hv
  change flux O d t j l y=_ at hf
  rw [hf]
  have hV : (fun a k => curvature O d t a k y)=
      fun a k => ConstructedConnectionC2Chart.curvature (NormalizedChartTransitionWindow.window d)
        (NormalizedChartTransitionWindow.window_image d) O (projIcc 0 T hT.le t) y a k :=
    funext (fun a => funext (fun k => (hv a k).symm))
  rw [hV]

theorem gradient_explicit (t : ℝ) (j l : Fin 4) :
    gradient O hpositive hr d t j l =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure] fun y =>
      WithLp.toLp 2 (fun m : Fin 4 => ∑ z : SmoothChartTwoFormH1.Pair,
        (testDerivative (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) y m • curvature O d t z.1 z.2 y+
          NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l y • curvatureGradient O hpositive hr d t z.1 z.2 y m)) :=
  NormalizedWindowTwoFormFlux.gradient_ae d _ _ j l

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedCurvatureFlux
