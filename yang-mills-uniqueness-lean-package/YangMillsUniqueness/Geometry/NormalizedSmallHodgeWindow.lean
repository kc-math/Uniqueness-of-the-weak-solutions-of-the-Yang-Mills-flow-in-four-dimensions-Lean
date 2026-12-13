import YangMillsUniqueness.Geometry.ConstructedNormalizedLocalSmallness
import YangMillsUniqueness.Geometry.ConstructedNormalizedBianchiEstimate
import YangMillsUniqueness.Geometry.NormalizedHodgeCutoff

/-! Construct an actual smaller normalized window on which the SAME
connection path satisfies the quantitative Hodge absorption condition
uniformly in time, also on every smaller child window. The genuine
working cutoff then gives actual curvature-gradient and critical
spatial estimates with Bianchi error controlled and no smallness premise.
Time-integrated gradient estimates remain separate. -/

namespace YangMillsUniqueness.Geometry.NormalizedSmallHodgeWindow
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

def coefficient (δ : ℝ) : ℝ := (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2
theorem coefficient_nonneg (δ : ℝ) : 0≤coefficient δ := by unfold coefficient; positivity
def threshold (δ : ℝ) : ℝ := 1/(2*(coefficient δ+1))
theorem threshold_positive (δ : ℝ) : 0<threshold δ := by
  have hK := coefficient_nonneg δ
  unfold threshold
  positivity

theorem absorption_of_le (δ n : ℝ) (hn : 0≤n) (hs : n≤threshold δ) : coefficient δ*n^2≤(1/2 : ℝ) := by
  have hK := coefficient_nonneg δ
  have hden : 0<2*(coefficient δ+1) := by positivity
  change n≤1/(2*(coefficient δ+1)) at hs
  have hm := (le_div_iff₀ hden).mp hs
  have hKn : coefficient δ*n≤(1/2 : ℝ) := by nlinarith
  have hnHalf : n≤(1/2 : ℝ) := by nlinarith [mul_nonneg hK hn]
  calc
    _ = (coefficient δ*n)*n := by ring
    _ ≤ (1/2 : ℝ)*(1/2 : ℝ) := mul_le_mul hKn hnHalf hn (by norm_num)
    _ ≤ _ := by norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (d : NormalizedChartTransitionWindow.Data p q b r)

theorem exists_window (δ : ℝ) : ∃ e : NormalizedChartTransitionWindow.Data p q b r,e.radius<d.radius ∧
    ∀ f : NormalizedChartTransitionWindow.Data p q b r,f.radius≤e.radius → ∀ t∈Icc (0 : ℝ) T,
      coefficient δ*‖ConstructedNormalizedCompactHodge.connectionFour O f t‖^2≤(1/2 : ℝ) := by
  obtain ⟨e,he,hs⟩ := ConstructedNormalizedLocalSmallness.exists_small_window_all_children O d (threshold_positive δ)
  exact ⟨e,he,fun f hf t ht => absorption_of_le δ _ (norm_nonneg _) (hs f hf t ht).le⟩

def window (δ : ℝ) : NormalizedChartTransitionWindow.Data p q b r := Classical.choose (exists_window O d δ)

theorem window_radius (δ : ℝ) : (window O d δ).radius<d.radius := (Classical.choose_spec (exists_window O d δ)).1

theorem small_child (δ : ℝ) (f : NormalizedChartTransitionWindow.Data p q b r) (hf : f.radius≤(window O d δ).radius)
    (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : coefficient δ*‖ConstructedNormalizedCompactHodge.connectionFour O f t‖^2≤(1/2 : ℝ) :=
  (Classical.choose_spec (exists_window O d δ)).2 f hf t ht

theorem inner_small (δ : ℝ) (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : coefficient δ*
    ‖ConstructedNormalizedCompactHodge.connectionFour O (NormalizedInteriorTransitionWindow.inner (window O d δ)) t‖^2≤(1/2 : ℝ) :=
  small_child O d δ _ (by change (window O d δ).radius/2≤(window O d δ).radius; linarith [(window O d δ).positive]) t ht

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
local notation "e" => NormalizedInteriorTransitionWindow.inner (window O d (1/64 : ℝ))
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "Lχ" => NormalizedHodgeCutoff.derivativeBound e s
local notation "hUχ" => NormalizedHodgeCutoff.support_window e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "hLχ" => NormalizedHodgeCutoff.derivativeBound_nonneg e s
local notation "hdχ" => (fun x _ => NormalizedHodgeCutoff.derivative_le e s x)

def gradient (t : ℝ) : GlobalH1TwoFormHodge.Gradients rank :=
  ConstructedNormalizedCompactHodge.gradient O hpositive hr e (χ).contDiff hUχ hbχ hLχ hdχ t

def criticalFour (t : ℝ) (i k : Fin 4) : Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  ConstructedNormalizedBianchiEstimate.criticalFour O hpositive hr e (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ t i k

def divergenceEnergy (t : ℝ) : ℝ :=
  ConstructedNormalizedCompactHodge.divergenceEnergy O hpositive hr e s (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ t

def lowerEnergy (t : ℝ) : ℝ := NormalizedSmoothMetricHodge.lowerEnergy s
  (ConstructedNormalizedCompactHodge.curvature O e (χ).contDiff hUχ hbχ t)

def valueEnergy (t : ℝ) : ℝ := ∑ i : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O e t i k‖^2

theorem gradient_energy_at {t : ℝ} (ht : t∈Ioc 0 T) :
    (∑ i : Fin 4,∑ k : Fin 4,‖gradient O d hpositive hr t i k‖^2)≤
      24*Lχ^2*valueEnergy O d t+48*divergenceEnergy O d hpositive hr t+48*lowerEnergy O d t :=
  ConstructedNormalizedBianchiEstimate.hodge_energy_at O hpositive hr e (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ s
    (by norm_num) ht (inner_small O d (1/64 : ℝ) t ⟨ht.1.le,ht.2⟩)

theorem critical_energy_at {t : ℝ} (ht : t∈Ioc 0 T) :
    (∑ i : Fin 4,∑ k : Fin 4,‖criticalFour O d hpositive hr t i k‖^2)≤(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (24*Lχ^2*valueEnergy O d t+48*divergenceEnergy O d hpositive hr t+48*lowerEnergy O d t) :=
  ConstructedNormalizedBianchiEstimate.critical_energy_at O hpositive hr e (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ s
    (by norm_num) ht (inner_small O d (1/64 : ℝ) t ⟨ht.1.le,ht.2⟩)

end
end YangMillsUniqueness.Geometry.NormalizedSmallHodgeWindow
