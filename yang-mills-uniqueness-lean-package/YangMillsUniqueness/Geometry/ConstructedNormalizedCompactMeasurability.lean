import YangMillsUniqueness.Geometry.NormalizedCutoffGradientOperator
import YangMillsUniqueness.Geometry.ConstructedNormalizedBianchiEstimate
import YangMillsUniqueness.Analysis.GlobalCriticalPathMeasurability

/-! The SAME constructed global cutoff curvature, weak gradient and
critical L4 field are genuinely strongly measurable in time. Actual
bounded cutoff operators and the actual global H1 graph embedding prove
this without assuming derivative time integrability or finite volume. -/

namespace YangMillsUniqueness.Geometry.ConstructedNormalizedCompactMeasurability
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "hsm" => NormalizedChartTransitionWindow.window_smooth d
local notation "hw" => NormalizedChartTransitionWindow.window_image d
variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)

theorem value_stronglyMeasurable (i k : Fin 4) :
    StronglyMeasurable (fun t => ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t i k) := by
  have he : (fun t => ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t i k)=
      fun t => NormalizedCompactFluxOperators.valueOperator d hχ hχbound (ConstructedNormalizedCurvatureFlux.curvature O d t i k) :=
    funext (fun t => NormalizedCutoffGradientOperator.value_eq d hχ hχU hχbound (ConstructedNormalizedCurvatureFlux.curvature O d t) i k)
  rw [he]
  exact (NormalizedCompactFluxOperators.valueOperator d hχ hχbound).continuous.comp_stronglyMeasurable
    (ConstructedCurvatureSmoothChart.value_stronglyMeasurable O w hsm hw i k)

theorem gradient_stronglyMeasurable (i k : Fin 4) :
    StronglyMeasurable (fun t => ConstructedNormalizedCompactHodge.gradient O hpositive hr d hχ hχU hχbound hL hdχ t i k) :=
  NormalizedCutoffGradientOperator.stronglyMeasurable_gradient d hχ hχU hχbound hL hdχ
    (ConstructedNormalizedCurvatureFlux.curvature O d) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d) i k
    (ConstructedCurvatureSmoothChart.value_stronglyMeasurable O w hsm hw i k)
    (ConstructedCurvatureSmoothChart.gradient_stronglyMeasurable O hpositive hr w hsm hw i k)

theorem critical_stronglyMeasurable (i k : Fin 4) :
    StronglyMeasurable (fun t => ConstructedNormalizedBianchiEstimate.criticalFour O hpositive hr d hχ hsχ hχU hχbound hL hdχ t i k) :=
  GlobalCriticalPathMeasurability.four_stronglyMeasurable
    (fun t => ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t i k)
    (fun t => ConstructedNormalizedCompactHodge.gradient O hpositive hr d hχ hχU hχbound hL hdχ t i k)
    (fun t => ConstructedNormalizedCompactHodge.weakGradient O hpositive hr d hχ hsχ hχU hχbound hL hdχ t i k)
    (value_stronglyMeasurable O d hχ hχU hχbound i k)
    (gradient_stronglyMeasurable O hpositive hr d hχ hχU hχbound hL hdχ i k)

theorem norm_critical_le (t : ℝ) (i k : Fin 4) :
    ‖ConstructedNormalizedBianchiEstimate.criticalFour O hpositive hr d hχ hsχ hχU hχbound hL hdχ t i k‖≤
      (SmoothBallSobolev.smoothConstant : ℝ)*‖ConstructedNormalizedCompactHodge.gradient O hpositive hr d hχ hχU hχbound hL hdχ t i k‖ :=
  TwoFormCriticalHodge.norm_four_le _ _ _ i k

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedCompactMeasurability
