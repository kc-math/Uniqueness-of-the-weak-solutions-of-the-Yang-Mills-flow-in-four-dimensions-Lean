import YangMillsUniqueness.Geometry.NormalizedCutoffCore
import YangMillsUniqueness.Geometry.ConstructedNormalizedBianchiEstimate
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization

/-! On an actual smaller chart window where the actual cutoff is one,
the SAME uncut curvature, its genuine weak gradient and its genuine
critical representative equal bounded restrictions of the global
cutoff fields. Gradient uniqueness avoids differentiating a zero
extension across its boundary. -/

namespace YangMillsUniqueness.Geometry.ConstructedNormalizedInterior
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ δ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (d : NormalizedChartTransitionWindow.Data p q b r)
  (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "core" => NormalizedCutoffCore.window d s
local notation "v" => NormalizedChartTransitionWindow.window core
local notation "χ" => NormalizedHodgeCutoff.cutoff d s
local notation "hUχ" => NormalizedHodgeCutoff.support_window d s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one d s x)
local notation "hLχ" => NormalizedHodgeCutoff.derivativeBound_nonneg d s
local notation "hdχ" => (fun x _ => NormalizedHodgeCutoff.derivative_le d s x)

theorem child_value_ae (e : NormalizedChartTransitionWindow.Data p q b r)
    (he : e.radius≤d.radius) (t : ℝ) (a k : Fin 4) :
    ConstructedNormalizedCurvatureFlux.curvature O e t a k =ᵐ[(NormalizedChartTransitionWindow.window e).sourceMeasure]
      ConstructedNormalizedCurvatureFlux.curvature O d t a k := by
  have hμ : (NormalizedChartTransitionWindow.window e).sourceMeasure≤(w).sourceMeasure :=
    Measure.restrict_mono_set volume (ball_subset_ball he)
  have hp := (SmoothChartTwoFormH1.values_ae w (NormalizedChartTransitionWindow.window_smooth d)
    (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num)
    (ConstructedCompactCurvatureHodge.values O t) a k).filter_mono (ae_mono hμ)
  filter_upwards [SmoothChartTwoFormH1.values_ae (NormalizedChartTransitionWindow.window e)
    (NormalizedChartTransitionWindow.window_smooth e) (NormalizedChartTransitionWindow.window_image e)
    2 (by norm_num) (ConstructedCompactCurvatureHodge.values O t) a k,hp] with y hc hp
  change ConstructedNormalizedCurvatureFlux.curvature O e t a k y=_ at hc
  change ConstructedNormalizedCurvatureFlux.curvature O d t a k y=_ at hp
  rw [hc,hp]
  rfl

theorem value_ae (t : ℝ) (a k : Fin 4) :
    ConstructedNormalizedCurvatureFlux.curvature O core t a k =ᵐ[(v).sourceMeasure]
      ConstructedNormalizedCompactHodge.curvature O d (χ).contDiff hUχ hbχ t a k := by
  filter_upwards [child_value_ae O d core (NormalizedCutoffCore.radius_lt d s).le t a k,
    ae_restrict_of_ae (CompactTwoFormHodge.value_ae (w).open_patch.measurableSet
      (χ).contDiff hUχ hbχ (ConstructedNormalizedCurvatureFlux.curvature O d t) a k),
    ae_restrict_mem (v).open_patch.measurableSet] with y hc hg hy
  change ConstructedNormalizedCompactHodge.curvature O d (χ).contDiff hUχ hbχ t a k y=_ at hg
  rw [hg,NormalizedCutoffCore.one d s hy,one_smul]
  exact hc

theorem value_eq (t : ℝ) (a k : Fin 4) :
    ConstructedNormalizedCurvatureFlux.curvature O core t a k =
      LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (v).U
        (ConstructedNormalizedCompactHodge.curvature O d (χ).contDiff hUχ hbχ t a k) :=
  Lp.ext ((value_ae O d s t a k).trans (LpToLpRestrictCLM_coeFn ℝ (v).U _).symm)

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
local instance finite_core : IsFiniteMeasure (domainMeasure (NormalizedChartTransitionWindow.window
    (NormalizedCutoffCore.window d s)).U) := (v).toWindow.source_finite

theorem gradient_eq (t : ℝ) (a k : Fin 4) :
    ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr core t a k =
      LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (v).U
        (ConstructedNormalizedCompactHodge.gradient O hpositive hr d (χ).contDiff hUχ hbχ hLχ hdχ t a k) := by
  have hg := WeakGradientOpenLocalization.restrict
    (ConstructedNormalizedCompactHodge.weakGradient O hpositive hr d (χ).contDiff
      (χ).hasCompactSupport hUχ hbχ hLχ hdχ t a k) (subset_univ (v).U)
  have hg' := SmoothWeakGradient.weakGradient_congr hg
    (LpToLpRestrictCLM_coeFn ℝ (v).U
      (ConstructedNormalizedCompactHodge.curvature O d (χ).contDiff hUχ hbχ t a k)).symm
    (LpToLpRestrictCLM_coeFn ℝ (v).U
      (ConstructedNormalizedCompactHodge.gradient O hpositive hr d (χ).contDiff hUχ hbχ hLχ hdχ t a k)).symm
  rw [←value_eq O d s t a k] at hg'
  exact LocalWeakGradientUniqueness.weakGradient_unique (v).open_patch _ _ _
    (NormalizedChartTransitionWindow.curvature_weakGradient core O hpositive hr t a k) hg'

def critical (t : ℝ) (a k : Fin 4) : Lp (MatrixFiber rank) 4 (v).sourceMeasure :=
  ConstructedCurvatureSmoothChart.critical O hpositive hr v
    (NormalizedChartTransitionWindow.window_smooth core) (NormalizedChartTransitionWindow.window_image core) t a k

theorem critical_ae (t : ℝ) (a k : Fin 4) : critical O d s hpositive hr t a k =ᵐ[(v).sourceMeasure]
    ConstructedNormalizedCurvatureFlux.curvature O core t a k :=
  ConstructedCurvatureSmoothChart.critical_compatible O hpositive hr v
    (NormalizedChartTransitionWindow.window_smooth core) (NormalizedChartTransitionWindow.window_image core) t a k

theorem critical_eq (t : ℝ) (a k : Fin 4) : critical O d s hpositive hr t a k =
    LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 4 (v).U
      (ConstructedNormalizedBianchiEstimate.criticalFour O hpositive hr d (χ).contDiff
        (χ).hasCompactSupport hUχ hbχ hLχ hdχ t a k) := by
  apply Lp.ext
  exact ((critical_ae O d s hpositive hr t a k).trans (value_ae O d s t a k)).trans
    ((LpToLpRestrictCLM_coeFn ℝ (v).U _).trans
      (ae_restrict_of_ae (ConstructedNormalizedBianchiEstimate.criticalFour_ae O hpositive hr d
        (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ t a k))).symm

theorem norm_gradient_le (t : ℝ) (a k : Fin 4) :
    ‖ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr core t a k‖≤
      ‖ConstructedNormalizedCompactHodge.gradient O hpositive hr d (χ).contDiff hUχ hbχ hLχ hdχ t a k‖ := by
  rw [gradient_eq O d s hpositive hr t a k]
  exact norm_Lp_toLp_restrict_le (v).U _

theorem norm_critical_le (t : ℝ) (a k : Fin 4) : ‖critical O d s hpositive hr t a k‖≤
    ‖ConstructedNormalizedBianchiEstimate.criticalFour O hpositive hr d (χ).contDiff
      (χ).hasCompactSupport hUχ hbχ hLχ hdχ t a k‖ := by
  rw [critical_eq O d s hpositive hr t a k]
  exact norm_Lp_toLp_restrict_le (v).U _

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedInterior
