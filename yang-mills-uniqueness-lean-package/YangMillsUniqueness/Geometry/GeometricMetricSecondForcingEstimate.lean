import YangMillsUniqueness.Analysis.WeightedDualRateEstimate
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureMetricRateSplit

/-! The actual second-physical-forcing error admits a Young estimate
against the SAME localized curvature H1 norm. All norm constants and
time integrability are constructed; no derivative of the forcing or
assumed Hodge estimate is introduced. -/
namespace YangMillsUniqueness.Geometry.GeometricMetricSecondForcingEstimate
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open NativeCurvatureDualPairing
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
  (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)



local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d
local notation "η" => GeometricNestedCurvatureCutoff.outer G c i hBU u v U V d
local notation "hχU" => GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d
local notation "hχV" => GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d
local notation "P" => GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "Q" => GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "B" => GeometricPhysicalCurvatureMetricEnergy.test G c i hBU u v U V d
local notation "κ" => BumpScalarProductData.data χ
local notation "bδ" => ConstructedGeneratorDifferenceFields.connectionDifference U V
local notation "f₂" => ConstructedTemporalEvolutionFields.forcing V
local notation "err" => GeometricPhysicalCurvatureMetricRateSplit.errorRate G c i hBU u v U V d hpositiveU hpositiveV hr
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)
abbrev Pair := Fin 4×Fin 4

def h1Energy (t : ℝ) : ℝ := ∑ α : Pair,‖P α.1 α.2 t‖^2

theorem h1Energy_nonneg (t : ℝ) : 0≤h1Energy G c i hBU u v U V d hpositiveU hpositiveV hr t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem h1Energy_integrable : IntegrableOn (h1Energy G c i hBU u v U V d hpositiveU hpositiveV hr) (Icc 0 T) := by
  apply integrable_finsetSum Finset.univ
  intro α _
  have hQ := GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr α.1 α.2
  exact ((Lp.memLp (Q α.1 α.2)).ae_eq hQ).integrable_norm_pow (by decide : 2≠0)

def dualConstant : ℝ := 4*(SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevScalarOperator.operator (rank := rank) κ‖

theorem dualConstant_nonneg : 0≤dualConstant G c i hBU u v U V d := by
  unfold dualConstant
  positivity

def constant : ℝ := (Fintype.card Pair : ℝ)*
  (WeightedDualRateEstimate.weightBound B*dualConstant G c i hBU u v U V d)^2/4

theorem constant_nonneg : 0≤constant G c i hBU u v U V d := by unfold constant;positivity

def forcingCoefficient (t : ℝ) : ℝ := ‖bδ t‖^2*‖f₂ t‖^2

theorem forcingCoefficient_integrable : IntegrableOn (forcingCoefficient G c i hBU u v U V) (Icc 0 T) := by
  have hb := ((ConstructedNativeCurvatureDualTime.continuous_connection U).sub
    (ConstructedNativeCurvatureDualTime.continuous_connection V)).norm.pow 2
  have hf : IntegrableOn (fun t => ‖f₂ t‖^2) (Icc 0 T) :=
    (Lp.memLp f₂).integrable_norm_pow (by decide : 2≠0)
  have he := hf.mul_continuousOn hb.continuousOn isCompact_Icc
  exact he.congr (Eventually.of_forall (fun _ => mul_comm _ _))

theorem error_young {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    ‖err t‖≤ε*h1Energy G c i hBU u v U V d hpositiveU hpositiveV hr t+
      (constant G c i hBU u v U V d/ε)*forcingCoefficient G c i hBU u v U V t := by
  have hB (α β : Pair) : B α β=B β α := by
    apply ContinuousLinearMap.ext
    intro z
    exact MetricCurvatureEnergyTest.operator_transpose η
      (GeometricPhysicalCurvatureMetricEnergy.outer_target G c i hBU u v U V d) α.1 α.2 β.1 β.2 z
  have hL (α : Pair) : ‖ConstructedCurvatureCommutatorDifference.error U V κ α.1 α.2 t‖≤
      dualConstant G c i hBU u v U V d*‖bδ t‖*‖f₂ t‖ :=
    ConstructedCurvatureCommutatorDifference.norm_error_le U V κ α.1 α.2 t
  have hc := dualConstant_nonneg G c i hBU u v U V d
  have hy := WeightedDualRateEstimate.rate_young B hB
    (fun α : Pair => ConstructedCurvatureCommutatorDifference.error U V κ α.1 α.2 t)
    (fun α : Pair => P α.1 α.2 t) (by positivity) hL hε
  calc
    _ ≤ ε*h1Energy G c i hBU u v U V d hpositiveU hpositiveV hr t+
        ((Fintype.card Pair : ℝ)*(WeightedDualRateEstimate.weightBound B*
          (dualConstant G c i hBU u v U V d*‖bδ t‖*‖f₂ t‖))^2)/(4*ε) := hy
    _ = _ := by
      dsimp only [constant,forcingCoefficient]
      field_simp [ne_of_gt hε]

theorem integrated_error_young {ε : ℝ} (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ τ in Icc 0 t,‖err τ‖)≤ε*(∫ τ in Icc 0 t,h1Energy G c i hBU u v U V d hpositiveU hpositiveV hr τ)+
      (constant G c i hBU u v U V d/ε)*∫ τ in Icc 0 t,forcingCoefficient G c i hBU u v U V τ := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hE := ((GeometricPhysicalCurvatureMetricRateSplit.errorRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs).norm
  have hH := (h1Energy_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs
  have hF := (forcingCoefficient_integrable G c i hBU u v U V).mono_set hs
  have he := integral_mono_ae hE ((hH.const_mul ε).add (hF.const_mul (constant G c i hBU u v U V d/ε)))
    (Eventually.of_forall (fun τ => error_young G c i hBU u v U V d hpositiveU hpositiveV hr hε τ))
  simpa only [Pi.add_apply,integral_add (hH.const_mul ε) (hF.const_mul (constant G c i hBU u v U V d/ε)),integral_const_mul] using he

end
end YangMillsUniqueness.Geometry.GeometricMetricSecondForcingEstimate
