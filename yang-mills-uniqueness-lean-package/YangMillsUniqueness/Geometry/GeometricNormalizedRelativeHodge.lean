import YangMillsUniqueness.Geometry.ConstructedNormalizedRelativeHodge
import YangMillsUniqueness.Geometry.GeometricNormalizedDifferenceFlux
import YangMillsUniqueness.Geometry.ConstructedCommonHodgeWindow
import YangMillsUniqueness.Spatial.SmoothTwoFormLowerBound

/-! A proved relative metric curvature Hodge comparison for the SAME
geometric temporal outputs, on an actually chosen common small window.
The right side contains actual forcing difference, native curvature
difference and the retained connection/second-curvature product. All
constants and the quantitative smallness are constructed. -/
namespace YangMillsUniqueness.Geometry.GeometricNormalizedRelativeHodge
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



local notation "δ₀" => (1/64 : ℝ)
local notation "D₀" => ConstructedCommonHodgeWindow.window U V d δ₀
local notation "e" => ConstructedCommonHodgeWindow.inner U V d δ₀
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "hχ" => NormalizedHodgeCutoff.support_window e s
local notation "hχS" => NormalizedHodgeCutoff.support_metric e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "Lχ" => NormalizedHodgeCutoff.derivativeBound e s
local notation "hLχ" => NormalizedHodgeCutoff.derivativeBound_nonneg e s
local notation "hdχ" => (fun x _ => NormalizedHodgeCutoff.derivative_le e s x)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)
local notation "Fδ" => GeometricNormalizedDifferenceFlux.forcingDifference G c i hBU u v U V

def forcingConstant : ℝ := 768*‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2

def curvatureConstant : ℝ := 48*Lχ^2+
  96*NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) e (L := Lχ)+
  48*SmoothTwoFormLowerBound.constant (NormalizedSmoothTwoFormFlux.productData s)

def connectionConstant : ℝ := 192+393216*(1+δ₀)^2

def gradient (t : ℝ) : GlobalH1TwoFormHodge.Gradients rank :=
  ConstructedNormalizedRelativeHodge.gradient U V hpositiveU hpositiveV hr e (χ).contDiff hχ hbχ hLχ hdχ t

def gradientEnergy (t : ℝ) : ℝ := ∑ z : Fin 4×Fin 4,
  ‖gradient G c i hBU u v U V d hpositiveU hpositiveV hr t z.1 z.2‖^2

def valueEnergy (t : ℝ) : ℝ := GeometricNormalizedDifferenceFlux.curvatureEnergy G c i hBU u v U V D₀ t

def connectionDifference (t : ℝ) : Lp (CoefficientFiber rank) 4 (volume : Measure Domain) :=
  ConstructedNormalizedRelativeHodge.connectionDifference U V e t

def secondCriticalEnergy (t : ℝ) : ℝ :=
  ConstructedNormalizedRelativeHodge.criticalEnergy V hpositiveV hr e (χ).contDiff (χ).hasCompactSupport hχ hbχ hLχ hdχ t

theorem lower_energy_le (t : ℝ) :
    ConstructedNormalizedRelativeHodge.lowerEnergy U V e s (χ).contDiff hχ hbχ t≤
      SmoothTwoFormLowerBound.constant (NormalizedSmoothTwoFormFlux.productData s)*valueEnergy G c i hBU u v U V d t := by
  have he := SmoothTwoFormLowerBound.compact_difference_energy_le (NormalizedSmoothTwoFormFlux.productData s)
    (NormalizedChartTransitionWindow.window e).open_patch.measurableSet (χ).contDiff hχ hbχ
    (ConstructedNormalizedCurvatureFlux.curvature U e t) (ConstructedNormalizedCurvatureFlux.curvature V e t)
  exact he

theorem valueEnergy_integrable : Integrable (valueEnergy G c i hBU u v U V d) ν :=
  GeometricNormalizedDifferenceFlux.curvatureEnergy_integrable G c i hBU u v U V D₀

theorem forcingEnergy_integrable : Integrable (fun t => ‖Fδ t‖^2) ν :=
  (GeometricNormalizedDifferenceFlux.forcingDifference_memLp G c i hBU u v U V).norm.integrable_sq

theorem gradient_energy_le_ae : ∀ᵐ t ∂ν,
    gradientEnergy G c i hBU u v U V d hpositiveU hpositiveV hr t≤
      forcingConstant G c i hBU u v U V d*‖Fδ t‖^2+
        curvatureConstant G c i hBU u v U V d*valueEnergy G c i hBU u v U V d t+
        connectionConstant*‖connectionDifference G c i hBU u v U V d t‖^2*
          secondCriticalEnergy G c i hBU u v U V d hpositiveV hr t := by
  filter_upwards [GeometricNormalizedDifferenceFlux.divergence_native_forcing_le_ae G c i hBU u v U V D₀
    hpositiveU hpositiveV hr (χ).contDiff (χ).hasCompactSupport hχ hbχ hLχ hdχ s hχS,
    ae_restrict_mem measurableSet_Ioo] with t hd ht
  have hp : t∈Ioc 0 T := ⟨ht.1,ht.2.le⟩
  have ha := ConstructedCommonHodgeWindow.inner_small_left U V d δ₀ t ⟨ht.1.le,ht.2.le⟩
  have he := ConstructedNormalizedRelativeHodge.gradient_energy_le_at U V hpositiveU hpositiveV hr e s
    (χ).contDiff (χ).hasCompactSupport hχ hbχ hLχ hdχ (by norm_num) hp ha
  have hvalue : ConstructedNormalizedRelativeHodge.valueEnergy U V e t=valueEnergy G c i hBU u v U V d t := by
    simp only [ConstructedNormalizedRelativeHodge.valueEnergy,valueEnergy,
      GeometricNormalizedDifferenceFlux.curvatureEnergy,GeometricNormalizedDifferenceFlux.curvatureDifference,
      Fintype.sum_prod_type,ConstructedCommonHodgeWindow.inner]
  have hgrad : (∑ j : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedRelativeHodge.gradient U V hpositiveU hpositiveV hr e
      (χ).contDiff hχ hbχ hLχ hdχ t j k‖^2)=gradientEnergy G c i hBU u v U V d hpositiveU hpositiveV hr t := by
    simp only [gradientEnergy,gradient,Fintype.sum_prod_type]
  rw [hvalue,hgrad] at he
  have hl := lower_energy_le G c i hBU u v U V d t
  change ConstructedNormalizedRelativeHodge.divergenceEnergy U V hpositiveU hpositiveV hr e s
    (χ).contDiff (χ).hasCompactSupport hχ hbχ hLχ hdχ t≤
      (8*‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2)*‖Fδ t‖^2+
        NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) e (L := Lχ)*valueEnergy G c i hBU u v U V d t at hd
  dsimp only [forcingConstant,curvatureConstant,connectionConstant,connectionDifference,secondCriticalEnergy]
  linarith

end
end YangMillsUniqueness.Geometry.GeometricNormalizedRelativeHodge
