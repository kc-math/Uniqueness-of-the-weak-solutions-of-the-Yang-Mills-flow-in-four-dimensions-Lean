import YangMillsUniqueness.Geometry.ConstructedNormalizedCompactHodge
import YangMillsUniqueness.Geometry.GeometricNormalizedCurvatureTime
import YangMillsUniqueness.Geometry.GeometricNormalizedFluxForcing
import YangMillsUniqueness.Geometry.NormalizedHodgeCutoff

/-! The SAME geometric compact cutoff covariant metric-flux divergence
has a genuine L2 time class. Its explicit bound uses only the existing
physical velocity and curvature value classes, with the dchi flux error
retained. The actual supported working cutoff is constructed. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedCompactFluxTime
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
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
local notation "d₀" => NormalizedInteriorTransitionWindow.inner d
local notation "w" => NormalizedChartTransitionWindow.window d₀
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

section ArbitraryCutoff
variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L)
  (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U,‖WeakCutoff.scalarGradient χ x‖≤L)

def timeClass (l : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (volume : Measure Domain)) 2 ν :=
  (NormalizedCompactFluxOperators.forcingOperator d₀ hχ hχbound l).compLpL 2 ν
      (GeometricNormalizedForcing.timeClass G c i hBU u O d)+
    ∑ j : Fin 4,(NormalizedCompactFluxOperators.derivativeOperator d₀ hχ hL hdχ j).compLpL 2 ν
      (GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l)

theorem norm_timeClass_le (l : Fin 4) : ‖timeClass G c i hBU u O d hχ hχbound hL hdχ l‖≤
    ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖*
      ‖GeometricTemporalMetricForcing.physicalVelocityClass G c i hBU u‖+
        L*(∑ j : Fin 4,‖GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l‖) := by
  have hf : ‖(NormalizedCompactFluxOperators.forcingOperator d₀ hχ hχbound l).compLpL 2 ν
      (GeometricNormalizedForcing.timeClass G c i hBU u O d)‖≤‖GeometricNormalizedForcing.timeClass G c i hBU u O d‖ := by
    calc
      _ ≤ ‖NormalizedCompactFluxOperators.forcingOperator (rank := rank) d₀ hχ hχbound l‖*
          ‖GeometricNormalizedForcing.timeClass G c i hBU u O d‖ :=
        (NormalizedCompactFluxOperators.forcingOperator d₀ hχ hχbound l).norm_compLp_le _
      _ ≤ 1*‖GeometricNormalizedForcing.timeClass G c i hBU u O d‖ :=
        mul_le_mul_of_nonneg_right (NormalizedCompactFluxOperators.norm_forcingOperator_le d₀ hχ hχbound l) (norm_nonneg _)
      _ = _ := one_mul _
  have hd (j : Fin 4) : ‖(NormalizedCompactFluxOperators.derivativeOperator d₀ hχ hL hdχ j).compLpL 2 ν
      (GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l)‖≤
        L*‖GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l‖ :=
    ((NormalizedCompactFluxOperators.derivativeOperator d₀ hχ hL hdχ j).norm_compLp_le _).trans
      (mul_le_mul_of_nonneg_right (NormalizedCompactFluxOperators.norm_derivativeOperator_le d₀ hχ hL hdχ j) (norm_nonneg _))
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact hf.trans (GeometricNormalizedForcing.norm_timeClass_le G c i hBU u O d)
  · calc
      _ ≤ ∑ j : Fin 4,‖(NormalizedCompactFluxOperators.derivativeOperator d₀ hχ hL hdχ j).compLpL 2 ν
          (GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 4,L*‖GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l‖ := Finset.sum_le_sum (fun j _ => hd j)
      _ = _ := (Finset.mul_sum _ _ _).symm

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
  {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall q δ) (hsχ : HasCompactSupport χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U)

theorem timeClass_ae (hχS : tsupport χ⊆ball (0 : Domain) (s.radius/4)) (l : Fin 4) :
    timeClass G c i hBU u O d hχ hχbound hL hdχ l =ᵐ[ν]
      fun t => ConstructedNormalizedCompactHodge.divergence O hpositive hr d₀ s hχ hsχ hχU hχbound hL hdχ t l := by
  filter_upwards [Lp.coeFn_add
      ((NormalizedCompactFluxOperators.forcingOperator d₀ hχ hχbound l).compLpL 2 ν (GeometricNormalizedForcing.timeClass G c i hBU u O d))
      (∑ j : Fin 4,(NormalizedCompactFluxOperators.derivativeOperator d₀ hχ hL hdχ j).compLpL 2 ν
        (GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l)),
    (NormalizedCompactFluxOperators.forcingOperator d₀ hχ hχbound l).coeFn_compLpL (GeometricNormalizedForcing.timeClass G c i hBU u O d),
    GeometricNormalizedForcing.timeClass_ae G c i hBU u O d,
    HilbertArrayLp.lp_sum_ae ν 2 Finset.univ (fun j => (NormalizedCompactFluxOperators.derivativeOperator d₀ hχ hL hdχ j).compLpL 2 ν
      (GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l)),
    ae_all_iff.mpr (fun j => (NormalizedCompactFluxOperators.derivativeOperator d₀ hχ hL hdχ j).coeFn_compLpL
      (GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l)),
    ae_all_iff.mpr (fun j => GeometricNormalizedCurvatureTime.fluxClass_ae G c i hBU u O d₀ j l),
    GeometricNormalizedFluxForcing.ae_weighted_forcing_eq_divergence G c i hBU u O d hpositive hr] with t he ha hq hs hd hF hID
  change timeClass G c i hBU u O d hχ hχbound hL hdχ l t=_ at he
  rw [he]
  change ((NormalizedCompactFluxOperators.forcingOperator d₀ hχ hχbound l).compLpL 2 ν
      (GeometricNormalizedForcing.timeClass G c i hBU u O d)) t+
    (∑ j : Fin 4,(NormalizedCompactFluxOperators.derivativeOperator d₀ hχ hL hdχ j).compLpL 2 ν
      (GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l)) t=_
  rw [ha,hq,hs]
  simp only [hd,hF]
  symm
  rw [ConstructedNormalizedCompactHodge.divergence_eq O hpositive hr d₀ s hχ hsχ hχU hχbound hL hdχ hχS t l,←hID]
  rfl

theorem divergence_memLp (hχS : tsupport χ⊆ball (0 : Domain) (s.radius/4)) (l : Fin 4) :
    MemLp (fun t => ConstructedNormalizedCompactHodge.divergence O hpositive hr d₀ s hχ hsχ hχU hχbound hL hdχ t l) 2 ν :=
  MemLp.ae_eq (timeClass_ae G c i hBU u O d hχ hχbound hL hdχ hpositive hr s hsχ hχU hχS l)
    (Lp.memLp (timeClass G c i hBU u O d hχ hχbound hL hdχ l))
end ArbitraryCutoff

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
  {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)
local notation "χ₀" => NormalizedHodgeCutoff.cutoff d₀ s
local notation "L₀" => NormalizedHodgeCutoff.derivativeBound d₀ s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one d₀ s x)
local notation "hdχ" => (fun x _ => NormalizedHodgeCutoff.derivative_le d₀ s x)

def workingDivergence (t : ℝ) (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  ConstructedNormalizedCompactHodge.divergence O hpositive hr d₀ s (χ₀).contDiff (χ₀).hasCompactSupport
    (NormalizedHodgeCutoff.support_window d₀ s) hbχ (NormalizedHodgeCutoff.derivativeBound_nonneg d₀ s) hdχ t l

def workingClass (l : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (volume : Measure Domain)) 2 ν :=
  timeClass G c i hBU u O d (χ₀).contDiff hbχ (NormalizedHodgeCutoff.derivativeBound_nonneg d₀ s) hdχ l

theorem workingClass_ae (l : Fin 4) : workingClass G c i hBU u O d s l =ᵐ[ν]
    fun t => workingDivergence G c i hBU u O d hpositive hr s t l :=
  timeClass_ae G c i hBU u O d (χ₀).contDiff hbχ (NormalizedHodgeCutoff.derivativeBound_nonneg d₀ s) hdχ
    hpositive hr s (χ₀).hasCompactSupport (NormalizedHodgeCutoff.support_window d₀ s) (NormalizedHodgeCutoff.support_metric d₀ s) l

theorem working_memLp (l : Fin 4) : MemLp (fun t => workingDivergence G c i hBU u O d hpositive hr s t l) 2 ν :=
  MemLp.ae_eq (workingClass_ae G c i hBU u O d hpositive hr s l) (Lp.memLp (workingClass G c i hBU u O d s l))

theorem norm_workingClass_le (l : Fin 4) : ‖workingClass G c i hBU u O d s l‖≤
    ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖*
      ‖GeometricTemporalMetricForcing.physicalVelocityClass G c i hBU u‖+
        L₀*(∑ j : Fin 4,‖GeometricNormalizedCurvatureTime.fluxClass G c i hBU u O d₀ j l‖) :=
  norm_timeClass_le G c i hBU u O d (χ₀).contDiff hbχ (NormalizedHodgeCutoff.derivativeBound_nonneg d₀ s) hdχ l

end
end YangMillsUniqueness.Geometry.GeometricNormalizedCompactFluxTime
