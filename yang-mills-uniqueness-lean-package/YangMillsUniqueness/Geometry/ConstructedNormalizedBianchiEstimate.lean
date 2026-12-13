import YangMillsUniqueness.Geometry.ConstructedNormalizedBianchi
import YangMillsUniqueness.Spatial.CutoffCovariantCyclicEnergy

/-! The actual chart Bianchi identity bounds the SAME cutoff cyclic
energy by the retained dchi wedge F error. The resulting actual metric
Hodge and critical Sobolev estimates depend only on curvature L2 values,
the SAME compact covariant flux divergence and metric lower terms,
subject to the explicit quantitative connection smallness. -/

namespace YangMillsUniqueness.Geometry.ConstructedNormalizedBianchiEstimate
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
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
variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)

theorem cyclicEnergy_le_at {t : ℝ} (ht : t∈Ioc 0 T) :
    ConstructedNormalizedCompactHodge.cyclicEnergy O hpositive hr d hχ hsχ hχU hχbound hL hdχ t≤
      9*L^2*(∑ i : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O d t i k‖^2) :=
  CutoffCovariantCyclicEnergy.cyclicEnergy_le (w).open_patch.measurableSet hχ hχU hχbound hL hdχ
    (ConstructedNormalizedCurvatureFlux.curvature O d t)
    (ConstructedNormalizedCompactHodge.covariant O hpositive hr d hχ hsχ hχU hχbound hL hdχ t)
    (ConstructedNormalizedBianchi.cutoff_cyclic_at O hpositive hr d hχ hsχ hχU hχbound hL hdχ ht)

def criticalFour (t : ℝ) (i k : Fin 4) : Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  TwoFormCriticalHodge.four (ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t)
    (ConstructedNormalizedCompactHodge.gradient O hpositive hr d hχ hχU hχbound hL hdχ t)
    (ConstructedNormalizedCompactHodge.weakGradient O hpositive hr d hχ hsχ hχU hχbound hL hdχ t) i k

theorem criticalFour_ae (t : ℝ) (i k : Fin 4) : criticalFour O hpositive hr d hχ hsχ hχU hχbound hL hdχ t i k =ᵐ[volume]
    ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t i k :=
  TwoFormCriticalHodge.four_ae _ _ _ i k

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)

theorem hodge_energy_at (hsmall : 1024*δ^2≤(1/2 : ℝ)) {t : ℝ} (ht : t∈Ioc 0 T)
    (ha : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      ‖ConstructedNormalizedCompactHodge.connectionFour O d t‖^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCompactHodge.gradient O hpositive hr d hχ hχU hχbound hL hdχ t i k‖^2)≤
      24*L^2*(∑ i : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O d t i k‖^2)+
        48*ConstructedNormalizedCompactHodge.divergenceEnergy O hpositive hr d s hχ hsχ hχU hχbound hL hdχ t+
        48*NormalizedSmoothMetricHodge.lowerEnergy s (ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t) := by
  have hH := ConstructedNormalizedCompactHodge.hodge_energy O hpositive hr d s hχ hsχ hχU hχbound hL hdχ hsmall t ha
  have hC := cyclicEnergy_le_at O hpositive hr d hχ hsχ hχU hχbound hL hdχ ht
  nlinarith

theorem critical_energy_at (hsmall : 1024*δ^2≤(1/2 : ℝ)) {t : ℝ} (ht : t∈Ioc 0 T)
    (ha : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      ‖ConstructedNormalizedCompactHodge.connectionFour O d t‖^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ k : Fin 4,‖criticalFour O hpositive hr d hχ hsχ hχU hχbound hL hdχ t i k‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*
        (24*L^2*(∑ i : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O d t i k‖^2)+
          48*ConstructedNormalizedCompactHodge.divergenceEnergy O hpositive hr d s hχ hsχ hχU hχbound hL hdχ t+
          48*NormalizedSmoothMetricHodge.lowerEnergy s (ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t)) := by
  have hc := TwoFormCriticalHodge.criticalEnergy_le_gradient (ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t)
    (ConstructedNormalizedCompactHodge.gradient O hpositive hr d hχ hχU hχbound hL hdχ t)
    (ConstructedNormalizedCompactHodge.weakGradient O hpositive hr d hχ hsχ hχU hχbound hL hdχ t)
  rw [GlobalH1TwoFormHodge.gradientEnergy_eq] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (hodge_energy_at O hpositive hr d hχ hsχ hχU hχbound hL hdχ s hsmall ht ha) (sq_nonneg _))

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedBianchiEstimate
