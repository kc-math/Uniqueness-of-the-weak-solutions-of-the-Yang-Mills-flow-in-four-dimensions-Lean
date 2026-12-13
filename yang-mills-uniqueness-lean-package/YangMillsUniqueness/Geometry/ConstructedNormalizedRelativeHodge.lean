import YangMillsUniqueness.Spatial.RelativeMetricTwoFormEnergy
import YangMillsUniqueness.Spatial.CompactTwoFormDifference
import YangMillsUniqueness.Geometry.ConstructedNormalizedBianchi

/-! The SAME two constructed normalized curvatures satisfy a relative
full metric Hodge estimate. Actual compact weak gradients, Bianchi and
skewness discharge the analytic hypotheses; only quantitative first
connection/metric smallness remains explicit at this spatial level. -/
namespace YangMillsUniqueness.Geometry.ConstructedNormalizedRelativeHodge
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric GlobalH1TwoFormHodge
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ δ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (hpU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hpV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (B t))
  (hr : 0<r) (d : NormalizedChartTransitionWindow.Data p q b r)
  (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)
  {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L)
  (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)
local notation "w" => NormalizedChartTransitionWindow.window d

def extendedConnection (t : ℝ) : Lp (CoefficientFiber rank) 4 (volume : Measure Domain) :=
  CompactCovariantTwoForm.connection (NormalizedChartTransitionWindow.window d).open_patch.measurableSet
    (ConstructedNormalizedCompactHodge.connectionFour U d t)

local notation "F₁" => ConstructedNormalizedCompactHodge.curvature U d hχ hχU hχbound
local notation "F₂" => ConstructedNormalizedCompactHodge.curvature V d hχ hχU hχbound
local notation "D₁" => ConstructedNormalizedCompactHodge.gradient U hpU hr d hχ hχU hχbound hL hdχ
local notation "D₂" => ConstructedNormalizedCompactHodge.gradient V hpV hr d hχ hχU hχbound hL hdχ
local notation "hw₁" => ConstructedNormalizedCompactHodge.weakGradient U hpU hr d hχ hsχ hχU hχbound hL hdχ
local notation "hw₂" => ConstructedNormalizedCompactHodge.weakGradient V hpV hr d hχ hsχ hχU hχbound hL hdχ
local notation "C₁" => ConstructedNormalizedCompactHodge.covariant U hpU hr d hχ hsχ hχU hχbound hL hdχ
local notation "C₂" => ConstructedNormalizedCompactHodge.covariant V hpV hr d hχ hsχ hχU hχbound hL hdχ
local notation "a₁" => extendedConnection U d
local notation "a₂" => extendedConnection V d

def value (t : ℝ) : Values rank := fun i k => F₁ t i k-F₂ t i k

def gradient (t : ℝ) : Gradients rank := fun i k => D₁ t i k-D₂ t i k

include hsχ in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem weakGradient (t : ℝ) (i k : Fin 4) : WeakGradient univ (value U V d hχ hχU hχbound t i k)
    (gradient U V hpU hpV hr d hχ hχU hχbound hL hdχ t i k) :=
  GlobalTwoFormDifference.weak_sub (F₁ t) (F₂ t) (D₁ t) (D₂ t) (hw₁ t) (hw₂ t) i k

def connectionDifference (t : ℝ) : Lp (CoefficientFiber rank) 4 (volume : Measure Domain) := a₁ t-a₂ t

def criticalEnergy (t : ℝ) : ℝ := GlobalCovariantTwoFormFlux.criticalEnergy (F₂ t) (D₂ t) (hw₂ t)

def cyclicEnergy (t : ℝ) : ℝ := TwoFormHodgeAlgebra.cyclicEnergy (derivative (fun i k => C₁ t i k-C₂ t i k))

def divergenceEnergy (t : ℝ) : ℝ := ∑ l : Fin 4,
  ‖ConstructedNormalizedCompactHodge.divergence U hpU hr d s hχ hsχ hχU hχbound hL hdχ t l-
    ConstructedNormalizedCompactHodge.divergence V hpV hr d s hχ hsχ hχU hχbound hL hdχ t l‖^2

def lowerEnergy (t : ℝ) : ℝ := NormalizedSmoothMetricHodge.lowerEnergy s (value U V d hχ hχU hχbound t)

def valueEnergy (t : ℝ) : ℝ := ∑ i : Fin 4,∑ k : Fin 4,
  ‖ConstructedNormalizedCurvatureFlux.curvature U d t i k-ConstructedNormalizedCurvatureFlux.curvature V d t i k‖^2

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem cyclicEnergy_le_at {t : ℝ} (ht : t∈Ioc 0 T) :
    cyclicEnergy U V hpU hpV hr d hχ hsχ hχU hχbound hL hdχ t≤9*L^2*valueEnergy U V d t :=
  CompactTwoFormDifference.cyclicEnergy_difference_le (w).open_patch.measurableSet hχ hχU hχbound
    (ConstructedNormalizedCurvatureFlux.curvature U d t) (ConstructedNormalizedCurvatureFlux.curvature V d t)
    hL hdχ (C₁ t) (C₂ t)
    (ConstructedNormalizedBianchi.cutoff_cyclic_at U hpU hr d hχ hsχ hχU hχbound hL hdχ ht)
    (ConstructedNormalizedBianchi.cutoff_cyclic_at V hpV hr d hχ hsχ hχU hχbound hL hdχ ht)

theorem gradient_energy_le_at (hsmall : 1024*δ^2≤(1/2 : ℝ)) {t : ℝ} (ht : t∈Ioc 0 T)
    (ha : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      ‖ConstructedNormalizedCompactHodge.connectionFour U d t‖^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ k : Fin 4,‖gradient U V hpU hpV hr d hχ hχU hχbound hL hdχ t i k‖^2)≤
      48*L^2*valueEnergy U V d t+
        96*divergenceEnergy U V hpU hpV hr d s hχ hsχ hχU hχbound hL hdχ t+
        48*lowerEnergy U V d s hχ hχU hχbound t+
        (192+393216*(1+δ)^2)*‖connectionDifference U V d t‖^2*
          criticalEnergy V hpV hr d hχ hsχ hχU hχbound hL hdχ t := by
  have ha' : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖a₁ t‖^2≤(1/2 : ℝ) := by
    dsimp only [extendedConnection]
    rwa [CompactCovariantTwoForm.norm_connection]
  have he := RelativeMetricTwoFormEnergy.gradient_energy_le (F₁ t) (F₂ t) (D₁ t) (D₂ t) (hw₁ t) (hw₂ t)
    (a₁ t) (a₂ t) s
    (ConstructedNormalizedCompactHodge.skew U d hχ hχU hχbound t)
    (ConstructedNormalizedCompactHodge.skew V d hχ hχU hχbound t) hsmall ha'
  have hc := cyclicEnergy_le_at U V hpU hpV hr d hχ hsχ hχU hχbound hL hdχ ht
  change (∑ i : Fin 4,∑ k : Fin 4,‖gradient U V hpU hpV hr d hχ hχU hχbound hL hdχ t i k‖^2)≤
    (16/3 : ℝ)*cyclicEnergy U V hpU hpV hr d hχ hsχ hχU hχbound hL hdχ t+
      96*divergenceEnergy U V hpU hpV hr d s hχ hsχ hχU hχbound hL hdχ t+
      48*lowerEnergy U V d s hχ hχU hχbound t+
      (192+393216*(1+δ)^2)*‖connectionDifference U V d t‖^2*
        criticalEnergy V hpV hr d hχ hsχ hχU hχbound hL hdχ t at he
  linarith

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedRelativeHodge
