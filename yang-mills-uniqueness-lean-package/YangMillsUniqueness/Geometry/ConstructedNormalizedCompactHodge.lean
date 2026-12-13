import YangMillsUniqueness.Geometry.ConstructedNormalizedCovariantFlux
import YangMillsUniqueness.Geometry.NormalizedCompactFluxOperators
import YangMillsUniqueness.Geometry.NormalizedSmoothMetricHodge

/-! Apply the genuine smooth-extension metric Hodge theorem to the
SAME constructed normalized curvature cutoff. Weak gradients, skewness,
connection extension and the full covariant flux-divergence identity
are derived from the actual fields. The quantitative connection
smallness hypothesis is explicit; deriving its uniform version remains. -/

namespace YangMillsUniqueness.Geometry.ConstructedNormalizedCompactHodge
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ δ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (d : NormalizedChartTransitionWindow.Data p q b r)
  (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "hsm" => NormalizedChartTransitionWindow.window_smooth d
local notation "hw" => NormalizedChartTransitionWindow.window_image d
local instance finite_window : IsFiniteMeasure (domainMeasure (NormalizedChartTransitionWindow.window d).U) := (w).toWindow.source_finite

def connectionFour (t : ℝ) : Lp (CoefficientFiber rank) 4 (w).sourceMeasure :=
  ConstructedCurvatureChartCovariant.connectionFour O w hw t

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem covariant_ae_four (t : ℝ) (i k : Fin 4) : ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t i k =ᵐ[(w).sourceMeasure]
    fun y => ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t i k y+
      WeakNeumannSolver.coefficientBracket (connectionFour O d t y) (ConstructedNormalizedCurvatureFlux.curvature O d t i k y) := by
  filter_upwards [ConstructedNormalizedCovariantFlux.covariant_ae O hpositive hr d t i k,
    ConstructedGaugeChartSobolev.connectionFour_compatible (w).toWindow hw O (projIcc 0 T hT.le t)] with y he ha
  change connectionFour O d t y=ConstructedNormalizedCovariantFlux.connection O d t y at ha
  rw [he,ha]

variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)

def curvature (t : ℝ) : GlobalH1TwoFormHodge.Values rank :=
  NormalizedCompactCovariantFlux.cutoffValue d hχ hχU hχbound (ConstructedNormalizedCurvatureFlux.curvature O d t)

def gradient (t : ℝ) : GlobalH1TwoFormHodge.Gradients rank :=
  NormalizedCompactCovariantFlux.cutoffGradient d hχ hχU hχbound hL hdχ
    (ConstructedNormalizedCurvatureFlux.curvature O d t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
include hsχ in
theorem weakGradient (t : ℝ) (i k : Fin 4) : WeakGradient univ (curvature O d hχ hχU hχbound t i k)
    (gradient O hpositive hr d hχ hχU hχbound hL hdχ t i k) :=
  CompactTwoFormHodge.weak (w).open_patch.measurableSet hχ hχU hχbound hL hdχ hsχ _ _
    (NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t) i k

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem skew (t : ℝ) (i k : Fin 4) : curvature O d hχ hχU hχbound t i k= -curvature O d hχ hχU hχbound t k i :=
  CompactTwoFormHodge.value_skew (w).open_patch.measurableSet hχ hχU hχbound _
    (ConstructedCurvatureSmoothChart.value_skew O w hsm hw t) i k

def covariant (t : ℝ) : GlobalH1TwoFormHodge.Gradients rank :=
  NormalizedCompactCovariantFlux.cutoffCovariant d hχ hsχ hχU hχbound hL hdχ
    (ConstructedNormalizedCurvatureFlux.curvature O d t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t)
    (NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t) (connectionFour O d t)

def divergence (t : ℝ) (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  NormalizedCompactCovariantFlux.divergence d s hχ hsχ hχU hχbound hL hdχ
    (ConstructedNormalizedCurvatureFlux.curvature O d t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t)
    (NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t) (connectionFour O d t) l

theorem divergence_eq (hχS : tsupport χ⊆ball (0 : Domain) (s.radius/4)) (t : ℝ) (l : Fin 4) :
    divergence O hpositive hr d s hχ hsχ hχU hχbound hL hdχ t l=
      NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ (ConstructedNormalizedCovariantFlux.divergence O hpositive hr d t)
        (ConstructedNormalizedCurvatureFlux.curvature O d t) l :=
  NormalizedCompactFluxOperators.divergence_eq d hχ hχU hχbound hL hdχ s hsχ
    (ConstructedNormalizedCurvatureFlux.curvature O d t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t)
    (ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t) (NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t)
    (connectionFour O d t) (covariant_ae_four O hpositive hr d t) hχS l

def cyclicEnergy (t : ℝ) : ℝ := TwoFormHodgeAlgebra.cyclicEnergy
  (GlobalH1TwoFormHodge.derivative (covariant O hpositive hr d hχ hsχ hχU hχbound hL hdχ t))

def divergenceEnergy (t : ℝ) : ℝ := ∑ l : Fin 4,‖divergence O hpositive hr d s hχ hsχ hχU hχbound hL hdχ t l‖^2

theorem hodge_energy (hsmall : 1024*δ^2≤(1/2 : ℝ)) (t : ℝ)
    (ha : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖connectionFour O d t‖^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ k : Fin 4,‖gradient O hpositive hr d hχ hχU hχbound hL hdχ t i k‖^2)≤
      (8/3 : ℝ)*cyclicEnergy O hpositive hr d hχ hsχ hχU hχbound hL hdχ t+
        48*divergenceEnergy O hpositive hr d s hχ hsχ hχU hχbound hL hdχ t+
        48*NormalizedSmoothMetricHodge.lowerEnergy s (curvature O d hχ hχU hχbound t) := by
  have ha' : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      ‖CompactCovariantTwoForm.connection (w).open_patch.measurableSet (connectionFour O d t)‖^2≤(1/2 : ℝ) := by
    rwa [CompactCovariantTwoForm.norm_connection]
  exact NormalizedSmoothMetricHodge.energy_small s (curvature O d hχ hχU hχbound t)
    (gradient O hpositive hr d hχ hχU hχbound hL hdχ t) (weakGradient O hpositive hr d hχ hsχ hχU hχbound hL hdχ t)
    (CompactCovariantTwoForm.connection (w).open_patch.measurableSet (connectionFour O d t))
    (skew O d hχ hχU hχbound t) hsmall ha'

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedCompactHodge
