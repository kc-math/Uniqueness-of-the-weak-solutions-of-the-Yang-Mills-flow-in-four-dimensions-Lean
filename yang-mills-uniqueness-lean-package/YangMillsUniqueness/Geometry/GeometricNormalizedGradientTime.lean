import YangMillsUniqueness.Geometry.GeometricNormalizedHodgeTimeEnergy
import YangMillsUniqueness.Geometry.ConstructedNormalizedCompactMeasurability

/-! The SAME actual chosen-window cutoff curvature has genuine
individual L2-in-time spatial-gradient and critical-L4 classes. Actual
measurability, the proved Hodge estimate and its genuinely integrable
right-hand side supply membership and explicit squared-norm bounds.
No curvature-gradient time estimate or energy time identity is assumed. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedGradientTime
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem component_le_total (E : Fin 4 → Fin 4 → ℝ)
    (hE : ∀ a k, 0 ≤ E a k) (a k : Fin 4) : E a k ≤ ∑ j, ∑ l, E j l := by
  have hk : E a k ≤ ∑ l, E a l :=
    Finset.single_le_sum (fun l _ => hE a l) (Finset.mem_univ k)
  have ha : (∑ l, E a l) ≤ ∑ j, ∑ l, E j l :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun l _ => hE j l))
      (Finset.mem_univ a)
  exact hk.trans ha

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
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
local notation "D₀" => NormalizedSmallHodgeWindow.window O d (1/64 : ℝ)
local notation "e" => NormalizedInteriorTransitionWindow.inner D₀
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "hUχ" => NormalizedHodgeCutoff.support_window e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "hLχ" => NormalizedHodgeCutoff.derivativeBound_nonneg e s
local notation "hdχ" => (fun x _ => NormalizedHodgeCutoff.derivative_le e s x)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

theorem gradient_stronglyMeasurable (a k : Fin 4) :
    StronglyMeasurable (fun t => NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k) :=
  ConstructedNormalizedCompactMeasurability.gradient_stronglyMeasurable O hpositive hr e (χ).contDiff hUχ hbχ hLχ hdχ a k

theorem critical_stronglyMeasurable (a k : Fin 4) :
    StronglyMeasurable (fun t => NormalizedSmallHodgeWindow.criticalFour O d hpositive hr t a k) :=
  ConstructedNormalizedCompactMeasurability.critical_stronglyMeasurable O hpositive hr e (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ a k

theorem gradient_energy_ae : ∀ᵐ t ∂ν,
    (∑ a : Fin 4,∑ k : Fin 4,‖NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k‖^2)≤
      GeometricNormalizedHodgeTimeEnergy.rhs G c i hBU u O d hpositive hr t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact NormalizedSmallHodgeWindow.gradient_energy_at O d hpositive hr ⟨ht.1,ht.2.le⟩

theorem gradient_component_bound (a k : Fin 4) : ∀ᵐ t ∂ν,
    ‖NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k‖^2≤
      GeometricNormalizedHodgeTimeEnergy.rhs G c i hBU u O d hpositive hr t := by
  filter_upwards [gradient_energy_ae G c i hBU u O d hpositive hr] with t ht
  exact (component_le_total
    (fun j l => ‖NormalizedSmallHodgeWindow.gradient O d hpositive hr t j l‖^2)
    (fun _ _ => sq_nonneg _) a k).trans ht

theorem gradient_norm_sq_integrable (a k : Fin 4) :
    Integrable (fun t => ‖NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k‖^2) ν := by
  apply (GeometricNormalizedHodgeTimeEnergy.rhs_integrable G c i hBU u O d hpositive hr).mono'
    ((gradient_stronglyMeasurable G c i hBU u O d hpositive hr a k).aestronglyMeasurable.norm.pow 2)
  filter_upwards [gradient_component_bound G c i hBU u O d hpositive hr a k] with t ht
  change ‖(‖NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k‖^2 : ℝ)‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact ht

theorem gradient_memLp (a k : Fin 4) : MemLp (fun t => NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k) 2 ν :=
  (memLp_two_iff_integrable_sq_norm (gradient_stronglyMeasurable G c i hBU u O d hpositive hr a k).aestronglyMeasurable).mpr
    (gradient_norm_sq_integrable G c i hBU u O d hpositive hr a k)

theorem critical_memLp (a k : Fin 4) : MemLp (fun t => NormalizedSmallHodgeWindow.criticalFour O d hpositive hr t a k) 2 ν :=
  ((gradient_memLp G c i hBU u O d hpositive hr a k).norm.const_mul (SmoothBallSobolev.smoothConstant : ℝ)).mono'
    (critical_stronglyMeasurable G c i hBU u O d hpositive hr a k).aestronglyMeasurable
    (Eventually.of_forall (fun t => ConstructedNormalizedCompactMeasurability.norm_critical_le O hpositive hr e
      (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ t a k))

def gradientClass (a k : Fin 4) : Lp (Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) 2 ν :=
  (gradient_memLp G c i hBU u O d hpositive hr a k).toLp (fun t => NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k)

def criticalClass (a k : Fin 4) : Lp (Lp (MatrixFiber rank) 4 (volume : Measure Domain)) 2 ν :=
  (critical_memLp G c i hBU u O d hpositive hr a k).toLp (fun t => NormalizedSmallHodgeWindow.criticalFour O d hpositive hr t a k)

theorem gradientClass_ae (a k : Fin 4) : gradientClass G c i hBU u O d hpositive hr a k =ᵐ[ν]
    fun t => NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k := MemLp.coeFn_toLp _

theorem criticalClass_ae (a k : Fin 4) : criticalClass G c i hBU u O d hpositive hr a k =ᵐ[ν]
    fun t => NormalizedSmallHodgeWindow.criticalFour O d hpositive hr t a k := MemLp.coeFn_toLp _

theorem sum_gradient_norm_sq_le :
    (∑ a : Fin 4,∑ k : Fin 4,‖gradientClass G c i hBU u O d hpositive hr a k‖^2)≤
      GeometricNormalizedHodgeTimeEnergy.bound G c i hBU u O d := by
  have hsum : Integrable (fun t => ∑ a : Fin 4,∑ k : Fin 4,‖NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k‖^2) ν :=
    integrable_finsetSum Finset.univ (fun a _ => integrable_finsetSum Finset.univ (fun k _ => gradient_norm_sq_integrable G c i hBU u O d hpositive hr a k))
  have he : (∫ t,∑ a : Fin 4,∑ k : Fin 4,‖NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k‖^2 ∂ν)=
      ∑ a : Fin 4,∑ k : Fin 4,‖gradientClass G c i hBU u O d hpositive hr a k‖^2 := by
    rw [integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum Finset.univ
      (fun k _ => gradient_norm_sq_integrable G c i hBU u O d hpositive hr a k))]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum Finset.univ (fun k _ => gradient_norm_sq_integrable G c i hBU u O d hpositive hr a k)]
    exact Finset.sum_congr rfl (fun k _ => BochnerL2Energy.integral_eq_norm_sq _ _ (gradientClass_ae G c i hBU u O d hpositive hr a k))
  rw [←he,←GeometricNormalizedHodgeTimeEnergy.rhs_integral G c i hBU u O d hpositive hr]
  exact integral_mono_ae hsum (GeometricNormalizedHodgeTimeEnergy.rhs_integrable G c i hBU u O d hpositive hr)
    (gradient_energy_ae G c i hBU u O d hpositive hr)

theorem norm_criticalClass_le (a k : Fin 4) : ‖criticalClass G c i hBU u O d hpositive hr a k‖≤
    (SmoothBallSobolev.smoothConstant : ℝ)*‖gradientClass G c i hBU u O d hpositive hr a k‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [gradientClass_ae G c i hBU u O d hpositive hr a k,criticalClass_ae G c i hBU u O d hpositive hr a k] with t hg hc
  rw [hg,hc]
  exact ConstructedNormalizedCompactMeasurability.norm_critical_le O hpositive hr e
    (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ t a k

theorem sum_critical_norm_sq_le :
    (∑ a : Fin 4,∑ k : Fin 4,‖criticalClass G c i hBU u O d hpositive hr a k‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*GeometricNormalizedHodgeTimeEnergy.bound G c i hBU u O d := by
  calc
    _ ≤ ∑ a : Fin 4,∑ k : Fin 4,(SmoothBallSobolev.smoothConstant : ℝ)^2*‖gradientClass G c i hBU u O d hpositive hr a k‖^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro k _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_criticalClass_le G c i hBU u O d hpositive hr a k) 2).trans_eq (mul_pow _ _ _)
    _ = (SmoothBallSobolev.smoothConstant : ℝ)^2*(∑ a : Fin 4,∑ k : Fin 4,‖gradientClass G c i hBU u O d hpositive hr a k‖^2) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_gradient_norm_sq_le G c i hBU u O d hpositive hr) (sq_nonneg _)

end
end YangMillsUniqueness.Geometry.GeometricNormalizedGradientTime
