import YangMillsUniqueness.Geometry.GeometricPhysicalHodgeCutoffData
import YangMillsUniqueness.Geometry.ConstructedNormalizedRelativeHodge
import YangMillsUniqueness.Geometry.GeometricNormalizedDifferenceFlux
import YangMillsUniqueness.Geometry.LocalizedNormalizedForcingBound
import YangMillsUniqueness.Spatial.SmoothTwoFormLowerBound

/-! The actual common-window relative Hodge estimate uses the normalized
pullback of the SAME physical energy cutoff. Its forcing stays localized;
native curvature, metric lower terms and the second-curvature product
are retained with constructed constants and actual common smallness. -/

namespace YangMillsUniqueness.Geometry.GeometricLocalizedRelativeHodge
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

local notation "δ₀" => (1/64 : ℝ)
local notation "D₀" => ConstructedCommonHodgeWindow.window U V d δ₀
local notation "e" => ConstructedCommonHodgeWindow.inner U V d δ₀
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "ψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff G c i hBU u v U V d
local notation "hψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d
local notation "hsψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_compact G c i hBU u v U V d
local notation "hψU" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_support G c i hBU u v U V d
local notation "hψS" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_metric_support G c i hBU u v U V d
local notation "hbψ" => (fun x _ => GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d x)
local notation "Lψ" => GeometricPhysicalHodgeCutoffData.derivativeBound G c i hBU u v U V d
local notation "hLψ" => GeometricPhysicalHodgeCutoffData.derivativeBound_nonneg G c i hBU u v U V d
local notation "hdψ" => (fun x _ => GeometricPhysicalHodgeCutoffData.derivative_le G c i hBU u v U V d x)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)
local notation "Fδ" => GeometricNormalizedDifferenceFlux.forcingDifference G c i hBU u v U V

def curvatureConstant : ℝ := 48*Lψ^2+
  96*NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) e (L := Lψ)+
  48*SmoothTwoFormLowerBound.constant (NormalizedSmoothTwoFormFlux.productData s)

def connectionConstant : ℝ := 192+393216*(1+δ₀)^2

def localizedForcing (t : ℝ) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  LocalizedNormalizedForcingBound.localizedOperator e hψ hbψ
    (NormalizedOneFormMetricOperator.weightedPull e (Fδ t))

def valueEnergy (t : ℝ) : ℝ :=
  GeometricNormalizedDifferenceFlux.curvatureEnergy G c i hBU u v U V D₀ t

def connectionDifference (t : ℝ) : Lp (CoefficientFiber rank) 4 (volume : Measure Domain) :=
  ConstructedNormalizedRelativeHodge.connectionDifference U V e t

theorem curvatureConstant_nonneg : 0≤curvatureConstant G c i hBU u v U V d := by
  unfold curvatureConstant
  have hc := NormalizedDifferenceFluxOperators.curvatureConstant_nonneg (rank := rank) e (L := Lψ)
  have hl := SmoothTwoFormLowerBound.constant_nonneg (NormalizedSmoothTwoFormFlux.productData s)
  positivity

theorem connectionConstant_nonneg : 0≤connectionConstant := by
  norm_num [connectionConstant]

theorem valueEnergy_integrable : Integrable (valueEnergy G c i hBU u v U V d) ν :=
  GeometricNormalizedDifferenceFlux.curvatureEnergy_integrable G c i hBU u v U V D₀

variable (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)

def gradient (t : ℝ) : GlobalH1TwoFormHodge.Gradients rank :=
  ConstructedNormalizedRelativeHodge.gradient U V hpositiveU hpositiveV hr e hψ hψU hbψ hLψ hdψ t

def gradientEnergy (t : ℝ) : ℝ := ∑ z : Fin 4×Fin 4,
  ‖gradient G c i hBU u v U V d hpositiveU hpositiveV hr t z.1 z.2‖^2

def divergenceEnergy (t : ℝ) : ℝ :=
  ConstructedNormalizedRelativeHodge.divergenceEnergy U V hpositiveU hpositiveV hr e s
    hψ hsψ hψU hbψ hLψ hdψ t

def secondCriticalEnergy (t : ℝ) : ℝ :=
  ConstructedNormalizedRelativeHodge.criticalEnergy V hpositiveV hr e hψ hsψ hψU hbψ hLψ hdψ t

theorem lower_energy_le (t : ℝ) :
    ConstructedNormalizedRelativeHodge.lowerEnergy U V e s hψ hψU hbψ t≤
      SmoothTwoFormLowerBound.constant (NormalizedSmoothTwoFormFlux.productData s)*
        valueEnergy G c i hBU u v U V d t := by
  exact SmoothTwoFormLowerBound.compact_difference_energy_le (NormalizedSmoothTwoFormFlux.productData s)
    (NormalizedChartTransitionWindow.window e).open_patch.measurableSet hψ hψU hbψ
    (ConstructedNormalizedCurvatureFlux.curvature U e t) (ConstructedNormalizedCurvatureFlux.curvature V e t)

theorem divergence_energy_le_ae : ∀ᵐ t ∂ν,
    divergenceEnergy G c i hBU u v U V d hpositiveU hpositiveV hr t≤
      8*‖localizedForcing G c i hBU u v U V d t‖^2+
        NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) e (L := Lψ)*
          valueEnergy G c i hBU u v U V d t := by
  filter_upwards [GeometricNormalizedDifferenceFlux.compactDivergence_eq_ae G c i hBU u v U V D₀
    hpositiveU hpositiveV hr hψ hsψ hψU hbψ hLψ hdψ s hψS] with t ht
  have he : (∑ l : Fin 4,‖GeometricNormalizedDifferenceFlux.compactDivergenceDifference
      G c i hBU u v U V D₀ hpositiveU hpositiveV hr hψ hsψ hψU hbψ hLψ hdψ s t l‖^2)=
      ∑ l : Fin 4,‖NormalizedCompactFluxOperators.rightHandSide e hψ hbψ hLψ hdψ
        (GeometricNormalizedDifferenceFlux.normalizedForcing G c i hBU u v U V D₀ t)
        (GeometricNormalizedDifferenceFlux.curvatureDifference G c i hBU u v U V D₀ t) l‖^2 :=
    Finset.sum_congr rfl (fun l _ =>
      congrArg (fun x : Lp (MatrixFiber rank) 2 (volume : Measure Domain) => ‖x‖^2) (ht l))
  change (∑ l : Fin 4,‖GeometricNormalizedDifferenceFlux.compactDivergenceDifference
    G c i hBU u v U V D₀ hpositiveU hpositiveV hr hψ hsψ hψU hbψ hLψ hdψ s t l‖^2)≤_
  rw [he]
  exact LocalizedNormalizedForcingBound.energy_le e hψ hψU hbψ hLψ hdψ _ _

theorem gradient_energy_le_ae : ∀ᵐ t ∂ν,
    gradientEnergy G c i hBU u v U V d hpositiveU hpositiveV hr t≤
      768*‖localizedForcing G c i hBU u v U V d t‖^2+
        curvatureConstant G c i hBU u v U V d*valueEnergy G c i hBU u v U V d t+
        connectionConstant*‖connectionDifference G c i hBU u v U V d t‖^2*
          secondCriticalEnergy G c i hBU u v U V d hpositiveV hr t := by
  filter_upwards [divergence_energy_le_ae G c i hBU u v U V d hpositiveU hpositiveV hr,
    ae_restrict_mem measurableSet_Ioo] with t hd ht
  have hp : t∈Ioc 0 T := ⟨ht.1,ht.2.le⟩
  have ha := ConstructedCommonHodgeWindow.inner_small_left U V d δ₀ t ⟨ht.1.le,ht.2.le⟩
  have he := ConstructedNormalizedRelativeHodge.gradient_energy_le_at U V hpositiveU hpositiveV hr e s
    hψ hsψ hψU hbψ hLψ hdψ (by norm_num) hp ha
  have hvalue : ConstructedNormalizedRelativeHodge.valueEnergy U V e t=
      valueEnergy G c i hBU u v U V d t := by
    simp only [ConstructedNormalizedRelativeHodge.valueEnergy,valueEnergy,
      GeometricNormalizedDifferenceFlux.curvatureEnergy,GeometricNormalizedDifferenceFlux.curvatureDifference,
      Fintype.sum_prod_type,ConstructedCommonHodgeWindow.inner]
  have hgrad : (∑ j : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedRelativeHodge.gradient U V
      hpositiveU hpositiveV hr e hψ hψU hbψ hLψ hdψ t j k‖^2)=
      gradientEnergy G c i hBU u v U V d hpositiveU hpositiveV hr t := by
    simp only [gradientEnergy,gradient,Fintype.sum_prod_type]
  rw [hvalue,hgrad] at he
  have hl := lower_energy_le G c i hBU u v U V d t
  change ConstructedNormalizedRelativeHodge.divergenceEnergy U V hpositiveU hpositiveV hr e s
    hψ hsψ hψU hbψ hLψ hdψ t≤
      8*‖localizedForcing G c i hBU u v U V d t‖^2+
        NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) e (L := Lψ)*
          valueEnergy G c i hBU u v U V d t at hd
  dsimp only [curvatureConstant,connectionConstant,connectionDifference,secondCriticalEnergy]
  linarith

end
end YangMillsUniqueness.Geometry.GeometricLocalizedRelativeHodge
