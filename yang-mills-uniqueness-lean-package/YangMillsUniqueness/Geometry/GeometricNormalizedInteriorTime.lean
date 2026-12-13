import YangMillsUniqueness.Geometry.GeometricNormalizedSobolevTime
import YangMillsUniqueness.Geometry.ConstructedNormalizedInterior

/-! Actual uncut curvature, its genuine weak spatial gradient and its
SAME critical representative have genuine L2 time classes on a smaller
normalized chart window. Actual bounded restrictions transfer the
previously verified cutoff classes and their quantitative bounds. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedInteriorTime
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
local notation "e" => NormalizedInteriorTransitionWindow.inner (NormalizedSmallHodgeWindow.window O d (1/64 : ℝ))
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "hUχ" => NormalizedHodgeCutoff.support_window e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

def window : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r :=
  NormalizedCutoffCore.window e s
local notation "v" => NormalizedChartTransitionWindow.window (window G c i hBU u O d)

theorem window_positive : 0<(window G c i hBU u O d).radius := NormalizedCutoffCore.positive e s

theorem window_cutoff_one {y : Domain} (hy : y∈(v).U) : NormalizedHodgeCutoff.cutoff e s y=1 :=
  NormalizedCutoffCore.one e s hy

def value (t : ℝ) (a k : Fin 4) : Lp (MatrixFiber rank) 2 (v).sourceMeasure :=
  ConstructedNormalizedCurvatureFlux.curvature O (window G c i hBU u O d) t a k

def valueClass (a k : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (v).sourceMeasure) 2 ν :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (v).U).compLpL 2 ν
    (GeometricNormalizedSobolevTime.valueClass G c i hBU u O d a k)

theorem valueClass_ae (a k : Fin 4) : valueClass G c i hBU u O d a k =ᵐ[ν]
    fun t => value G c i hBU u O d t a k := by
  filter_upwards [(LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (v).U).coeFn_compLpL
      (GeometricNormalizedSobolevTime.valueClass G c i hBU u O d a k),
    GeometricNormalizedSobolevTime.valueClass_ae G c i hBU u O d a k] with t he hv
  change valueClass G c i hBU u O d a k t=_ at he
  rw [he,hv]
  exact (ConstructedNormalizedInterior.value_eq O e s t a k).symm

theorem value_memLp (a k : Fin 4) : MemLp (fun t => value G c i hBU u O d t a k) 2 ν :=
  MemLp.ae_eq (valueClass_ae G c i hBU u O d a k) (Lp.memLp (valueClass G c i hBU u O d a k))

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hr : 0<r)

def gradient (t : ℝ) (a k : Fin 4) : Lp (CoefficientFiber rank) 2 (v).sourceMeasure :=
  ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr (window G c i hBU u O d) t a k

def critical (t : ℝ) (a k : Fin 4) : Lp (MatrixFiber rank) 4 (v).sourceMeasure :=
  ConstructedNormalizedInterior.critical O e s hpositive hr t a k

theorem weakGradient (t : ℝ) (a k : Fin 4) : WeakGradient (v).U
    (value G c i hBU u O d t a k) (gradient G c i hBU u O d hpositive hr t a k) :=
  NormalizedChartTransitionWindow.curvature_weakGradient (window G c i hBU u O d) O hpositive hr t a k

theorem critical_ae (t : ℝ) (a k : Fin 4) : critical G c i hBU u O d hpositive hr t a k =ᵐ[(v).sourceMeasure]
    value G c i hBU u O d t a k := ConstructedNormalizedInterior.critical_ae O e s hpositive hr t a k

def gradientClass (a k : Fin 4) : Lp (Lp (CoefficientFiber rank) 2 (v).sourceMeasure) 2 ν :=
  (LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (v).U).compLpL 2 ν
    (GeometricNormalizedGradientTime.gradientClass G c i hBU u O d hpositive hr a k)

def criticalClass (a k : Fin 4) : Lp (Lp (MatrixFiber rank) 4 (v).sourceMeasure) 2 ν :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 4 (v).U).compLpL 2 ν
    (GeometricNormalizedGradientTime.criticalClass G c i hBU u O d hpositive hr a k)

theorem gradientClass_ae (a k : Fin 4) : gradientClass G c i hBU u O d hpositive hr a k =ᵐ[ν]
    fun t => gradient G c i hBU u O d hpositive hr t a k := by
  filter_upwards [(LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (v).U).coeFn_compLpL
      (GeometricNormalizedGradientTime.gradientClass G c i hBU u O d hpositive hr a k),
    GeometricNormalizedGradientTime.gradientClass_ae G c i hBU u O d hpositive hr a k] with t he hg
  change gradientClass G c i hBU u O d hpositive hr a k t=_ at he
  rw [he,hg]
  exact (ConstructedNormalizedInterior.gradient_eq O e s hpositive hr t a k).symm

theorem criticalClass_ae (a k : Fin 4) : criticalClass G c i hBU u O d hpositive hr a k =ᵐ[ν]
    fun t => critical G c i hBU u O d hpositive hr t a k := by
  filter_upwards [(LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 4 (v).U).coeFn_compLpL
      (GeometricNormalizedGradientTime.criticalClass G c i hBU u O d hpositive hr a k),
    GeometricNormalizedGradientTime.criticalClass_ae G c i hBU u O d hpositive hr a k] with t he hc
  change criticalClass G c i hBU u O d hpositive hr a k t=_ at he
  rw [he,hc]
  exact (ConstructedNormalizedInterior.critical_eq O e s hpositive hr t a k).symm

theorem gradient_memLp (a k : Fin 4) : MemLp (fun t => gradient G c i hBU u O d hpositive hr t a k) 2 ν :=
  MemLp.ae_eq (gradientClass_ae G c i hBU u O d hpositive hr a k)
    (Lp.memLp (gradientClass G c i hBU u O d hpositive hr a k))

theorem critical_memLp (a k : Fin 4) : MemLp (fun t => critical G c i hBU u O d hpositive hr t a k) 2 ν :=
  MemLp.ae_eq (criticalClass_ae G c i hBU u O d hpositive hr a k)
    (Lp.memLp (criticalClass G c i hBU u O d hpositive hr a k))

theorem norm_gradientClass_le (a k : Fin 4) : ‖gradientClass G c i hBU u O d hpositive hr a k‖≤
    ‖GeometricNormalizedGradientTime.gradientClass G c i hBU u O d hpositive hr a k‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [gradientClass_ae G c i hBU u O d hpositive hr a k,
    GeometricNormalizedGradientTime.gradientClass_ae G c i hBU u O d hpositive hr a k] with t hi hg
  rw [hi,hg]
  exact ConstructedNormalizedInterior.norm_gradient_le O e s hpositive hr t a k

theorem norm_criticalClass_le (a k : Fin 4) : ‖criticalClass G c i hBU u O d hpositive hr a k‖≤
    ‖GeometricNormalizedGradientTime.criticalClass G c i hBU u O d hpositive hr a k‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [criticalClass_ae G c i hBU u O d hpositive hr a k,
    GeometricNormalizedGradientTime.criticalClass_ae G c i hBU u O d hpositive hr a k] with t hi hc
  rw [hi,hc]
  exact ConstructedNormalizedInterior.norm_critical_le O e s hpositive hr t a k

theorem sum_gradient_norm_sq_le :
    (∑ a : Fin 4,∑ k : Fin 4,‖gradientClass G c i hBU u O d hpositive hr a k‖^2)≤
      GeometricNormalizedHodgeTimeEnergy.bound G c i hBU u O d := by
  apply le_trans _ (GeometricNormalizedGradientTime.sum_gradient_norm_sq_le G c i hBU u O d hpositive hr)
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro k _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradientClass_le G c i hBU u O d hpositive hr a k) 2

theorem sum_critical_norm_sq_le :
    (∑ a : Fin 4,∑ k : Fin 4,‖criticalClass G c i hBU u O d hpositive hr a k‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*GeometricNormalizedHodgeTimeEnergy.bound G c i hBU u O d := by
  apply le_trans _ (GeometricNormalizedGradientTime.sum_critical_norm_sq_le G c i hBU u O d hpositive hr)
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro k _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_criticalClass_le G c i hBU u O d hpositive hr a k) 2

end
end YangMillsUniqueness.Geometry.GeometricNormalizedInteriorTime
