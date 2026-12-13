import YangMillsUniqueness.Geometry.GeometricPhysicalHodgeCutoffData
import YangMillsUniqueness.Geometry.GeometricRelativeHodgeTime
import YangMillsUniqueness.Spatial.BoundedScalarLpOperator

/-! The actual physical energy cutoff's normalized critical curvature
is the bounded scalar multiplier of the same canonical critical field.
This identifies the genuine L4 class and proves its time integrability. -/
namespace YangMillsUniqueness.Geometry.GeometricLocalizedCriticalTime
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
local notation "e" => ConstructedCommonHodgeWindow.inner U V d (1/64 : ℝ)
local notation "d₀" => ConstructedCommonHodgeWindow.first U d (1/64 : ℝ)
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "ψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff G c i hBU u v U V d
local notation "hψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d
local notation "hsψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_compact G c i hBU u v U V d
local notation "hψU" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_support G c i hBU u v U V d
local notation "hbψ" => (fun x _ => GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d x)
local notation "hLψ" => GeometricPhysicalHodgeCutoffData.derivativeBound_nonneg G c i hBU u v U V d
local notation "hdψ" => (fun x _ => GeometricPhysicalHodgeCutoffData.derivative_le G c i hBU u v U V d x)
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "hχU" => NormalizedHodgeCutoff.support_window e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "hLχ" => NormalizedHodgeCutoff.derivativeBound_nonneg e s
local notation "hdχ" => (fun x _ => NormalizedHodgeCutoff.derivative_le e s x)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

def multiplierData : BoundedScalarLpOperator.Data (volume : Measure Domain) where
  value := ψ
  measurable := (hψ).continuous.aestronglyMeasurable
  bound := 1
  nonneg := zero_le_one
  bounded := Eventually.of_forall (GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d)

def multiplier : Lp (MatrixFiber rank) 4 (volume : Measure Domain) →L[ℝ]
    Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  BoundedScalarLpOperator.operator (multiplierData G c i hBU u v U V d) 4

variable
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)

def four (t : ℝ) (j k : Fin 4) : Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  ConstructedNormalizedBianchiEstimate.criticalFour V hpositiveV hr e hψ hsψ hψU hbψ hLψ hdψ t j k

def canonicalFour (t : ℝ) (j k : Fin 4) : Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  NormalizedSmallHodgeWindow.criticalFour V d₀ hpositiveV hr t j k

theorem four_eq (t : ℝ) (j k : Fin 4) :
    four G c i hBU u v U V d hpositiveV hr t j k=
      multiplier G c i hBU u v U V d (canonicalFour G c i hBU u v U V d hpositiveV hr t j k) := by
  have hl := ConstructedNormalizedBianchiEstimate.criticalFour_ae V hpositiveV hr e hψ hsψ hψU hbψ hLψ hdψ t j k
  have hc := ConstructedNormalizedBianchiEstimate.criticalFour_ae V hpositiveV hr e (χ).contDiff (χ).hasCompactSupport
    hχU hbχ hLχ hdχ t j k
  apply Lp.ext
  filter_upwards [hl,hc,
    CompactTwoFormHodge.value_ae (NormalizedChartTransitionWindow.window e).open_patch.measurableSet hψ hψU hbψ
      (ConstructedNormalizedCurvatureFlux.curvature V e t) j k,
    CompactTwoFormHodge.value_ae (NormalizedChartTransitionWindow.window e).open_patch.measurableSet
      (χ).contDiff hχU hbχ (ConstructedNormalizedCurvatureFlux.curvature V e t) j k,
    BoundedScalarLpOperator.operator_ae (multiplierData G c i hBU u v U V d) 4
      (canonicalFour G c i hBU u v U V d hpositiveV hr t j k)] with y hl hc hpψ hpχ ho
  change four G c i hBU u v U V d hpositiveV hr t j k y=_ at hl
  change canonicalFour G c i hBU u v U V d hpositiveV hr t j k y=_ at hc
  change multiplier G c i hBU u v U V d (canonicalFour G c i hBU u v U V d hpositiveV hr t j k) y=_ at ho
  rw [hl,ho]
  change ConstructedNormalizedCompactHodge.curvature V e hψ hψU hbψ t j k y=
    ψ y • canonicalFour G c i hBU u v U V d hpositiveV hr t j k y
  rw [hc]
  change CompactTwoFormHodge.value (NormalizedChartTransitionWindow.window e).open_patch.measurableSet
      hψ hψU hbψ (ConstructedNormalizedCurvatureFlux.curvature V e t) j k y=
    ψ y • CompactTwoFormHodge.value (NormalizedChartTransitionWindow.window e).open_patch.measurableSet
      (χ).contDiff hχU hbχ (ConstructedNormalizedCurvatureFlux.curvature V e t) j k y
  rw [hpψ,hpχ]
  by_cases hy : y∈tsupport ψ
  · rw [GeometricPhysicalHodgeCutoffData.normalizedCutoff_one_region G c i hBU u v U V d hy,one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_smul]

theorem norm_four_le (t : ℝ) (j k : Fin 4) :
    ‖four G c i hBU u v U V d hpositiveV hr t j k‖≤
      ‖canonicalFour G c i hBU u v U V d hpositiveV hr t j k‖ := by
  rw [four_eq G c i hBU u v U V d hpositiveV hr t j k]
  exact (BoundedScalarLpOperator.norm_multiply_le (multiplierData G c i hBU u v U V d) 4 _).trans_eq (one_mul _)

theorem four_memLp (j k : Fin 4) : MemLp (fun t => four G c i hBU u v U V d hpositiveV hr t j k) 2 ν := by
  have hm := (multiplier G c i hBU u v U V d).comp_memLp'
    (GeometricNormalizedGradientTime.critical_memLp G c i hBU v V d₀ hpositiveV hr j k)
  exact (memLp_congr_ae (Eventually.of_forall (fun t =>
    four_eq G c i hBU u v U V d hpositiveV hr t j k))).mpr hm

def criticalEnergy (t : ℝ) : ℝ := ∑ j : Fin 4,∑ k : Fin 4,
  ‖four G c i hBU u v U V d hpositiveV hr t j k‖^2

theorem criticalEnergy_integrable : IntegrableOn (criticalEnergy G c i hBU u v U V d hpositiveV hr) (Icc 0 T) := by
  have he : Integrable (criticalEnergy G c i hBU u v U V d hpositiveV hr) ν :=
    integrable_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ (fun k _ =>
      (four_memLp G c i hBU u v U V d hpositiveV hr j k).norm.integrable_sq))
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he

theorem criticalEnergy_le (t : ℝ) : criticalEnergy G c i hBU u v U V d hpositiveV hr t≤
    GeometricNormalizedRelativeHodge.secondCriticalEnergy G c i hBU u v U V d hpositiveV hr t := by
  change (∑ j : Fin 4,∑ k : Fin 4,‖four G c i hBU u v U V d hpositiveV hr t j k‖^2)≤
    ∑ j : Fin 4,∑ k : Fin 4,‖canonicalFour G c i hBU u v U V d hpositiveV hr t j k‖^2
  exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_four_le G c i hBU u v U V d hpositiveV hr t j k) 2))


theorem criticalEnergy_eq (t : ℝ) : criticalEnergy G c i hBU u v U V d hpositiveV hr t=
    ConstructedNormalizedRelativeHodge.criticalEnergy V hpositiveV hr e hψ hsψ hψU hbψ hLψ hdψ t := rfl

theorem criticalEnergy_nonneg (t : ℝ) : 0≤criticalEnergy G c i hBU u v U V d hpositiveV hr t :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

def fourClass (j k : Fin 4) : Lp (Lp (MatrixFiber rank) 4 (volume : Measure Domain)) 2 ν :=
  (four_memLp G c i hBU u v U V d hpositiveV hr j k).toLp
    (fun t => four G c i hBU u v U V d hpositiveV hr t j k)

theorem fourClass_ae (j k : Fin 4) : fourClass G c i hBU u v U V d hpositiveV hr j k =ᵐ[ν]
    fun t => four G c i hBU u v U V d hpositiveV hr t j k := MemLp.coeFn_toLp _

def connectionCoefficient (t : ℝ) : ℝ :=
  ‖GeometricNormalizedRelativeHodge.connectionDifference G c i hBU u v U V d t‖^2*
    criticalEnergy G c i hBU u v U V d hpositiveV hr t

theorem connectionCoefficient_integrable : IntegrableOn
    (connectionCoefficient G c i hBU u v U V d hpositiveV hr) (Icc 0 T) := by
  have he := (criticalEnergy_integrable G c i hBU u v U V d hpositiveV hr).mul_continuousOn
    ((GeometricRelativeHodgeTime.continuous_connectionDifference G c i hBU u v U V d).norm.pow 2).continuousOn isCompact_Icc
  exact he.congr (Eventually.of_forall (fun _ => mul_comm _ _))

end
end YangMillsUniqueness.Geometry.GeometricLocalizedCriticalTime
