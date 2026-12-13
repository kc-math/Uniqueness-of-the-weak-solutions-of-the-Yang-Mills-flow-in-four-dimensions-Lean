import YangMillsUniqueness.Geometry.GeometricPhysicalH1Recovery
import YangMillsUniqueness.Geometry.GeometricLocalizedForcingDissipation
import YangMillsUniqueness.Geometry.GeometricLocalizedHodgeTime

/-! The SAME physical curvature-difference H1 test is controlled by
its actual localized metric forcing dissipation, native curvature error
and actual connection/second-curvature coefficient. Both chart norms
and the full H1 value-plus-gradient norm are retained. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalLocalizedHodge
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
local notation "d₁" => GeometricPhysicalHodgeCutoffData.datum G c i hBU u v U V d
local notation "Ci" => GeometricPhysicalH1Recovery.inverseConstant G c i hBU u v U V d
local notation "Cf" => GeometricLocalizedForcingDissipation.constant G c i hBU u v U V d
local notation "Cv" => GeometricLocalizedRelativeHodge.curvatureConstant G c i hBU u v U V d
local notation "Cb" => GeometricLocalizedRelativeHodge.connectionConstant
local notation "D" => GeometricPhysicalCurvatureForcingDissipation.dissipation G c i hBU u v U V d₁
local notation "Ev" => GeometricLocalizedRelativeHodge.valueEnergy G c i hBU u v U V d
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def dissipationConstant : ℝ := Ci*(768*Cf)
def curvatureConstant : ℝ := Ci*(1+Cv)
def connectionConstant : ℝ := Ci*Cb

theorem dissipationConstant_nonneg : 0≤dissipationConstant G c i hBU u v U V d := by
  have hi := GeometricPhysicalH1Recovery.inverseConstant_nonneg G c i hBU u v U V d
  have hf := GeometricLocalizedForcingDissipation.constant_nonneg G c i hBU u v U V d
  unfold dissipationConstant
  positivity

theorem curvatureConstant_nonneg : 0≤curvatureConstant G c i hBU u v U V d := by
  have hi := GeometricPhysicalH1Recovery.inverseConstant_nonneg G c i hBU u v U V d
  have hv := GeometricLocalizedRelativeHodge.curvatureConstant_nonneg G c i hBU u v U V d
  unfold curvatureConstant
  positivity

theorem connectionConstant_nonneg : 0≤connectionConstant G c i hBU u v U V d :=
  mul_nonneg (GeometricPhysicalH1Recovery.inverseConstant_nonneg G c i hBU u v U V d)
    GeometricLocalizedRelativeHodge.connectionConstant_nonneg

theorem localizedForcing_eq : GeometricLocalizedRelativeHodge.localizedForcing G c i hBU u v U V d=
    GeometricLocalizedForcingDissipation.normalizedForcing G c i hBU u v U V d := rfl

theorem valueEnergy_eq (t : ℝ) : ConstructedNormalizedRelativeHodge.valueEnergy U V e t=Ev t := by
  simp only [ConstructedNormalizedRelativeHodge.valueEnergy,GeometricLocalizedRelativeHodge.valueEnergy,
    GeometricNormalizedDifferenceFlux.curvatureEnergy,GeometricNormalizedDifferenceFlux.curvatureDifference,
    Fintype.sum_prod_type,ConstructedCommonHodgeWindow.inner]

variable (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)
local notation "Gd" => GeometricLocalizedRelativeHodge.gradientEnergy G c i hBU u v U V d hpositiveU hpositiveV hr
local notation "B" => GeometricLocalizedHodgeTime.connectionCoefficient G c i hBU u v U V d hpositiveV hr
local notation "H" => GeometricMetricSecondForcingEstimate.h1Energy G c i hBU u v U V d₁ hpositiveU hpositiveV hr
local notation "CD" => dissipationConstant G c i hBU u v U V d
local notation "CV" => curvatureConstant G c i hBU u v U V d
local notation "CB" => connectionConstant G c i hBU u v U V d

theorem gradient_le_dissipation_ae : ∀ᵐ t ∂ν,Gd t≤768*Cf*D t+Cv*Ev t+Cb*B t := by
  have hg := GeometricLocalizedRelativeHodge.gradient_energy_le_ae G c i hBU u v U V d hpositiveU hpositiveV hr
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hg
  filter_upwards [hg] with t ht
  have hf := GeometricLocalizedForcingDissipation.norm_sq_le_dissipation G c i hBU u v U V d t
  rw [localizedForcing_eq G c i hBU u v U V d] at ht
  have ht' : Gd t≤768*‖GeometricLocalizedForcingDissipation.normalizedForcing G c i hBU u v U V d t‖^2+
      Cv*Ev t+Cb*B t := by
    simpa only [GeometricLocalizedHodgeTime.connectionCoefficient,mul_assoc] using ht
  nlinarith

theorem h1_le_dissipation_ae : ∀ᵐ t ∂ν,H t≤CD*D t+CV*Ev t+CB*B t := by
  have hm : ∀ᵐ t ∂ν,t∈Ioc (0 : ℝ) T := by
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [gradient_le_dissipation_ae G c i hBU u v U V d hpositiveU hpositiveV hr,hm] with t hg ht
  have hh := GeometricPhysicalH1Recovery.physical_h1_le_native G c i hBU u v U V d hpositiveU hpositiveV hr ht
  change H t≤Ci*(ConstructedNormalizedRelativeHodge.valueEnergy U V e t+Gd t) at hh
  rw [valueEnergy_eq G c i hBU u v U V d] at hh
  calc
    _ ≤ Ci*(Ev t+Gd t) := hh
    _ ≤ Ci*(Ev t+(768*Cf*D t+Cv*Ev t+Cb*B t)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hg _) (GeometricPhysicalH1Recovery.inverseConstant_nonneg G c i hBU u v U V d)
    _ = _ := by dsimp only [dissipationConstant,curvatureConstant,connectionConstant];ring

def remainder (t : ℝ) : ℝ := CV*Ev t+CB*B t

theorem remainder_integrable : IntegrableOn (remainder G c i hBU u v U V d hpositiveV hr) (Icc 0 T) :=
  ((GeometricLocalizedHodgeTime.valueEnergy_integrable G c i hBU u v U V d).const_mul CV).add
    ((GeometricLocalizedHodgeTime.connectionCoefficient_integrable G c i hBU u v U V d hpositiveV hr).const_mul CB)

theorem h1_prefix_le {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ τ in Icc 0 t,H τ)≤CD*(∫ τ in Icc 0 t,D τ)+
      ∫ τ in Icc 0 t,remainder G c i hBU u v U V d hpositiveV hr τ := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hH := (GeometricMetricSecondForcingEstimate.h1Energy_integrable G c i hBU u v U V d₁ hpositiveU hpositiveV hr).mono_set hs
  have hD := ((GeometricPhysicalCurvatureForcingDissipation.dissipation_integrable G c i hBU u v U V d₁).mono_set hs).const_mul CD
  have hR := (remainder_integrable G c i hBU u v U V d hpositiveV hr).mono_set hs
  have hb := ae_restrict_of_ae_restrict_of_subset hs
    (h1_le_dissipation_ae G c i hBU u v U V d hpositiveU hpositiveV hr)
  have he := integral_mono_ae hH (hD.add hR) (hb.mono (fun _ hx => by simpa only [Pi.add_def,remainder,add_assoc] using hx))
  have hi : (∫ τ in Icc 0 t,(CD*D τ+remainder G c i hBU u v U V d hpositiveV hr τ))=
      CD*(∫ τ in Icc 0 t,D τ)+∫ τ in Icc 0 t,remainder G c i hBU u v U V d hpositiveV hr τ := by
    rw [integral_add hD hR,integral_const_mul]
  exact he.trans_eq hi

end
end YangMillsUniqueness.Geometry.GeometricPhysicalLocalizedHodge
