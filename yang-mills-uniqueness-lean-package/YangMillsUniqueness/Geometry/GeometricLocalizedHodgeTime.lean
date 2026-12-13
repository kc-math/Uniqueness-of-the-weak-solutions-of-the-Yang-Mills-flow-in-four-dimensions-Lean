import YangMillsUniqueness.Geometry.GeometricLocalizedRelativeHodge
import YangMillsUniqueness.Geometry.GeometricLocalizedCriticalTime
import YangMillsUniqueness.Geometry.GeometricNormalizedGradientTime
import YangMillsUniqueness.Analysis.LpZeroExtensionLinear

/-! The localized relative Hodge inequality has genuine L1 time data,
actual gradient L2 classes and every prefix bound. Its critical field
is the bounded multiplier of the same canonical critical class, and
the exact physical energy cutoff is retained in the forcing norm. -/
namespace YangMillsUniqueness.Geometry.GeometricLocalizedHodgeTime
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
local notation "d₁" => ConstructedCommonHodgeWindow.first U d δ₀
local notation "e" => ConstructedCommonHodgeWindow.inner U V d δ₀
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff G c i hBU u v U V d
local notation "hsmχ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d
local notation "hχ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_support G c i hBU u v U V d
local notation "hbχ" => (fun x _ => GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d x)
local notation "hLχ" => GeometricPhysicalHodgeCutoffData.derivativeBound_nonneg G c i hBU u v U V d
local notation "hdχ" => (fun x _ => GeometricPhysicalHodgeCutoffData.derivative_le G c i hBU u v U V d x)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)
local notation "K" => GeometricLocalizedRelativeHodge.secondCriticalEnergy G c i hBU u v U V d hpositiveV hr
local notation "bδ" => GeometricLocalizedRelativeHodge.connectionDifference G c i hBU u v U V d
local notation "Q" => GeometricLocalizedRelativeHodge.gradient G c i hBU u v U V d hpositiveU hpositiveV hr
local notation "Eg" => GeometricLocalizedRelativeHodge.gradientEnergy G c i hBU u v U V d hpositiveU hpositiveV hr
local notation "Ev" => GeometricLocalizedRelativeHodge.valueEnergy G c i hBU u v U V d
local notation "fδ" => GeometricLocalizedRelativeHodge.localizedForcing G c i hBU u v U V d
local notation "Cf" => (768 : ℝ)
local notation "Cv" => GeometricLocalizedRelativeHodge.curvatureConstant G c i hBU u v U V d
local notation "Cb" => GeometricLocalizedRelativeHodge.connectionConstant
private theorem entry_le_sum {J : Type*} [Fintype J] (f : J → ℝ) (hf : ∀ j,0≤f j) (j : J) :
    f j≤∑ k,f k := Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)

theorem secondCriticalEnergy_eq :
    GeometricLocalizedCriticalTime.criticalEnergy G c i hBU u v U V d hpositiveV hr=K := by
  funext t
  exact GeometricLocalizedCriticalTime.criticalEnergy_eq G c i hBU u v U V d hpositiveV hr t

theorem secondCriticalEnergy_integrable : IntegrableOn K (Icc 0 T) := by
  have he := GeometricLocalizedCriticalTime.criticalEnergy_integrable G c i hBU u v U V d hpositiveV hr
  rwa [secondCriticalEnergy_eq G c i hBU u v U V d hpositiveV hr] at he

theorem continuous_connectionDifference : Continuous bδ := by
  let w := NormalizedChartTransitionWindow.window e
  let hw := NormalizedChartTransitionWindow.window_image e
  let P : Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)) →L[ℝ]
      Lp (CoefficientFiber rank) 4 w.sourceMeasure :=
    NonlinearChartDifferential.pullL w.toWindow (ConstructedGaugeChart.image_measure_le w.toWindow hw) 4 (by norm_num)
  let X := LpZeroExtensionLinear.map (H := CoefficientFiber rank) (volume : Measure Domain) w.U w.open_patch.measurableSet 4
  have hU : Continuous (fun t => ConstructedNormalizedRelativeHodge.extendedConnection U e t) :=
    X.continuous.comp (P.continuous.comp (U.four_continuous.comp (continuous_projIcc (h := hT.le))))
  have hV : Continuous (fun t => ConstructedNormalizedRelativeHodge.extendedConnection V e t) :=
    X.continuous.comp (P.continuous.comp (V.four_continuous.comp (continuous_projIcc (h := hT.le))))
  exact hU.sub hV

def connectionCoefficient (t : ℝ) : ℝ := ‖bδ t‖^2*K t

theorem connectionCoefficient_integrable : IntegrableOn
    (connectionCoefficient G c i hBU u v U V d hpositiveV hr) (Icc 0 T) := by
  have he := (secondCriticalEnergy_integrable G c i hBU u v U V d hpositiveV hr).mul_continuousOn
    ((continuous_connectionDifference G c i hBU u v U V d).norm.pow 2).continuousOn isCompact_Icc
  exact he.congr (Eventually.of_forall (fun _ => mul_comm _ _))

def rhs (t : ℝ) : ℝ := Cf*‖fδ t‖^2+Cv*Ev t+Cb*connectionCoefficient G c i hBU u v U V d hpositiveV hr t

theorem forcing_memLp : MemLp fδ 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hp := (GeometricNormalizedDifferenceFlux.forcingDifference_memLp G c i hBU u v U V).continuousLinearMap_comp
    (NormalizedOneFormMetricOperator.weightedPull e)
  exact hp.continuousLinearMap_comp (LocalizedNormalizedForcingBound.localizedOperator e hsmχ hbχ)

theorem forcingEnergy_integrable : IntegrableOn (fun t => ‖fδ t‖^2) (Icc 0 T) := by
  have he := (forcing_memLp G c i hBU u v U V d).norm.integrable_sq
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he

theorem valueEnergy_integrable : IntegrableOn Ev (Icc 0 T) := by
  have he := GeometricLocalizedRelativeHodge.valueEnergy_integrable G c i hBU u v U V d
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he

theorem rhs_integrable : IntegrableOn (rhs G c i hBU u v U V d hpositiveV hr) (Icc 0 T) :=
  (((forcingEnergy_integrable G c i hBU u v U V d).const_mul Cf).add
    ((valueEnergy_integrable G c i hBU u v U V d).const_mul Cv)).add
    ((connectionCoefficient_integrable G c i hBU u v U V d hpositiveV hr).const_mul Cb)

theorem gradient_energy_le_ae : ∀ᵐ t ∂ν,Eg t≤rhs G c i hBU u v U V d hpositiveV hr t := by
  have he := GeometricLocalizedRelativeHodge.gradient_energy_le_ae G c i hBU u v U V d hpositiveU hpositiveV hr
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
  exact he.mono (fun _ ht => by simpa only [rhs,connectionCoefficient,mul_assoc] using ht)

theorem gradient_stronglyMeasurable (j k : Fin 4) : StronglyMeasurable (fun t => Q t j k) :=
  (ConstructedNormalizedCompactMeasurability.gradient_stronglyMeasurable U hpositiveU hr e hsmχ hχ hbχ hLχ hdχ j k).sub
    (ConstructedNormalizedCompactMeasurability.gradient_stronglyMeasurable V hpositiveV hr e hsmχ hχ hbχ hLχ hdχ j k)

theorem component_energy_le (j k : Fin 4) (t : ℝ) : ‖Q t j k‖^2≤Eg t :=
  entry_le_sum (fun z : Fin 4×Fin 4 => ‖Q t z.1 z.2‖^2) (fun _ => sq_nonneg _) (j,k)

theorem component_energy_integrable (j k : Fin 4) : IntegrableOn (fun t => ‖Q t j k‖^2) (Icc 0 T) := by
  apply (rhs_integrable G c i hBU u v U V d hpositiveV hr).mono'
    ((gradient_stronglyMeasurable G c i hBU u v U V d hpositiveU hpositiveV hr j k).aestronglyMeasurable.norm.pow 2)
  filter_upwards [gradient_energy_le_ae G c i hBU u v U V d hpositiveU hpositiveV hr] with t ht
  change ‖(‖Q t j k‖^2 : ℝ)‖≤rhs G c i hBU u v U V d hpositiveV hr t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (component_energy_le G c i hBU u v U V d hpositiveU hpositiveV hr j k t).trans ht

theorem gradient_memLp (j k : Fin 4) : MemLp (fun t => Q t j k) 2 ν :=
  (memLp_two_iff_integrable_sq_norm
    (gradient_stronglyMeasurable G c i hBU u v U V d hpositiveU hpositiveV hr j k).aestronglyMeasurable).mpr
      (component_energy_integrable G c i hBU u v U V d hpositiveU hpositiveV hr j k)

def gradientClass (j k : Fin 4) : Lp (Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) 2 ν :=
  (gradient_memLp G c i hBU u v U V d hpositiveU hpositiveV hr j k).toLp (fun t => Q t j k)

theorem gradientClass_ae (j k : Fin 4) : gradientClass G c i hBU u v U V d hpositiveU hpositiveV hr j k =ᵐ[ν]
    fun t => Q t j k := MemLp.coeFn_toLp _

theorem gradientEnergy_integrable : IntegrableOn Eg (Icc 0 T) :=
  integrable_finsetSum Finset.univ (fun (z : Fin 4×Fin 4) _ =>
    component_energy_integrable G c i hBU u v U V d hpositiveU hpositiveV hr z.1 z.2)

theorem integrated_gradient_energy_le {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ τ in Icc 0 t,Eg τ)≤Cf*(∫ τ in Icc 0 t,‖fδ τ‖^2)+Cv*(∫ τ in Icc 0 t,Ev τ)+
      Cb*∫ τ in Icc 0 t,connectionCoefficient G c i hBU u v U V d hpositiveV hr τ := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hG := (gradientEnergy_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs
  have hf := ((forcingEnergy_integrable G c i hBU u v U V d).mono_set hs).const_mul Cf
  have hv := ((valueEnergy_integrable G c i hBU u v U V d).mono_set hs).const_mul Cv
  have hb := ((connectionCoefficient_integrable G c i hBU u v U V d hpositiveV hr).mono_set hs).const_mul Cb
  have he := integral_mono_ae hG ((hf.add hv).add hb)
    (ae_restrict_of_ae_restrict_of_subset hs (gradient_energy_le_ae G c i hBU u v U V d hpositiveU hpositiveV hr))
  have hsplit := (integral_add (hf.add hv) hb).trans
    (congrArg (fun z : ℝ => z+∫ τ in Icc 0 t,Cb*connectionCoefficient G c i hBU u v U V d hpositiveV hr τ)
      (integral_add hf hv))
  have hi : (∫ τ in Icc 0 t,rhs G c i hBU u v U V d hpositiveV hr τ)=
      Cf*(∫ τ in Icc 0 t,‖fδ τ‖^2)+Cv*(∫ τ in Icc 0 t,Ev τ)+
        Cb*∫ τ in Icc 0 t,connectionCoefficient G c i hBU u v U V d hpositiveV hr τ := by
    simpa only [rhs,Pi.add_apply,integral_const_mul] using hsplit
  exact he.trans_eq hi

end
end YangMillsUniqueness.Geometry.GeometricLocalizedHodgeTime
