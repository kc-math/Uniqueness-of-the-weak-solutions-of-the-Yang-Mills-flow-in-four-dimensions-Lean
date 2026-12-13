import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureMetricEnergy
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureCutoffGradient
import YangMillsUniqueness.Geometry.MetricCurvatureSignedRate
import YangMillsUniqueness.Analysis.ConstructedCurvatureDifferenceSkew

/-! Realize the signed metric curvature curl pairing on the SAME
constructed physical H1 difference path. Native and global representatives
are identified using genuine cutoff transport, with no derivative premise. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureSignedRate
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
  (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)



local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d
local notation "η" => GeometricNestedCurvatureCutoff.outer G c i hBU u v U V d
local notation "hχU" => GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d
local notation "hχV" => GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d
local notation "parent" => CompactBundleCover.patches i
local notation "hχB" => GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d χ hχU
local notation "hη" => GeometricPhysicalCurvatureMetricEnergy.outer_target G c i hBU u v U V d
local notation "hone" => fun x hx => GeometricNestedCurvatureCutoff.one_on_energy_support G c i hBU u v U V d (x := x) hx
local notation "P" => GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "F" => ConstructedCovariantCurvatureDifference.value U V
local notation "D" => ConstructedCovariantCurvatureDifference.ordinary U V hpositiveU hpositiveV hr
local notation "C" => ConstructedCovariantCurvatureDifference.relative U V hpositiveU hpositiveV hr
local notation "a₁" => ConstructedNativeCurvatureDualTime.connection U
local notation "μ" => domainMeasure (ball b r)

theorem value_native {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    GlobalSobolevGraph.value (P j k t) =ᵐ[volume] fun x => χ x • F j k t x := by
  let P₁ := GeometricPhysicalCurvatureH1Local.path G c i hBU u U d χ hχU hpositiveU hr j k t
  let P₂ := GeometricPhysicalCurvatureH1Local.path G c i hBU v V d χ hχV hpositiveV hr j k t
  have hF : F j k t =ᵐ[μ] fun x => ConstructedPositiveCurvatureRegularity.component U j k t x-
      ConstructedPositiveCurvatureRegularity.component V j k t x := by
    dsimp only [ConstructedCovariantCurvatureDifference.value]
    rw [ConstructedCurvatureGradientFields.value_at U ht,ConstructedCurvatureGradientFields.value_at V ht]
    exact Lp.coeFn_sub _ _
  have hc := CompactNativeSobolevGraph.cutoff_congr χ hχB measurableSet_ball _ _ hF
  have hp : GlobalSobolevGraph.value (P j k t)=GlobalSobolevGraph.value P₁-GlobalSobolevGraph.value P₂ :=
    map_sub _ P₁ P₂
  rw [hp]
  filter_upwards [Lp.coeFn_sub (GlobalSobolevGraph.value P₁) (GlobalSobolevGraph.value P₂),
    GeometricPhysicalCurvatureCutoffGradient.value_native G c i hBU u U d χ hχU hpositiveU hr ht j k,
    GeometricPhysicalCurvatureCutoffGradient.value_native G c i hBU v V d χ hχV hpositiveV hr ht j k,hc] with x hs hU hV he
  rw [hs]
  change GlobalSobolevGraph.value P₁ x-GlobalSobolevGraph.value P₂ x=_
  rw [hU,hV,he,smul_sub]

def pairedRate (X : NativeCurvatureDualPairing.NativeOne rank b r) (t : ℝ) : ℝ :=
  MetricCurvatureEnergyFlux.pairedRate χ η hη (a₁ t) (fun j k => P j k t) X


theorem pairedRate_eq_negative_divergence {t : ℝ} (ht : t∈Ioc 0 T)
    (X : NativeCurvatureDualPairing.NativeOne rank b r) :
    pairedRate G c i hBU u v U V d hpositiveU hpositiveV hr X t=
      -2*(∫ x,MetricCurvatureSignedRate.main parent hBU χ (fun j k => F j k t) (fun j k => C j k t) X x ∂μ)-
        4*(∫ x,MetricCurvatureSignedRate.cutoff parent hBU χ (fun j k => F j k t) X x ∂μ) :=
  MetricCurvatureSignedRate.pairedRate_eq_negative_divergence parent hBU χ η hχB hη hone
    (a₁ t) (fun j k => F j k t) (fun j k => D j k t) (fun j k => C j k t)
    (fun j k => ConstructedCovariantCurvatureDifference.ordinary_weak U V hpositiveU hpositiveV hr j k t)
    (fun j k => ConstructedCovariantCurvatureDifference.relative_ae U V hpositiveU hpositiveV hr j k t)
    (ConstructedCurvatureDifferenceSkew.value_skew_ae U V t)
    (ConstructedCurvatureDifferenceSkew.relative_skew_ae U V hpositiveU hpositiveV hr t)
    (fun j k => P j k t) (fun j k => value_native G c i hBU u v U V d hpositiveU hpositiveV hr ht j k) X

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureSignedRate
