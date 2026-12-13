import YangMillsUniqueness.Geometry.GeometricMetricConnectionRemainder
import YangMillsUniqueness.Geometry.GeometricMetricCutoffRemainder
import YangMillsUniqueness.Geometry.GeometricMetricSecondForcingEstimate

/-! The actual zero-initial intrinsic curvature energy retains negative
forcing dissipation while all three forcing remainders and the full
metric generator reaction receive proved prefix bounds. This inequality
precedes Hodge coercivity, cover transfer and the final two absorptions. -/
namespace YangMillsUniqueness.Geometry.GeometricMetricForcingRemainderEnergy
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



local notation "E" => GeometricPhysicalCurvatureMetricEnergy.energy G c i hBU u v U V d
local notation "D" => GeometricPhysicalCurvatureForcingDissipation.dissipation G c i hBU u v U V d
local notation "J" => GeometricPhysicalCurvatureForcingDissipation.connectionError G c i hBU u v U V d hpositiveV hr
local notation "cut" => GeometricPhysicalCurvatureForcingDissipation.cutoffError G c i hBU u v U V d
local notation "signed" => GeometricPhysicalCurvatureMetricRateSplit.signedForcing G c i hBU u v U V d hpositiveV hr
local notation "err" => GeometricPhysicalCurvatureMetricRateSplit.errorRate G c i hBU u v U V d hpositiveU hpositiveV hr
local notation "Cj" => GeometricMetricConnectionRemainder.constant G c i hBU
local notation "Cc" => GeometricMetricCutoffRemainder.constant G c i hBU u v U V d
local notation "Ce" => GeometricMetricSecondForcingEstimate.constant G c i hBU u v U V d
local notation "Cg" => GeometricMetricGeneratorEstimate.comparisonConstant G c i hBU u v U V d
local notation "Kj" => GeometricMetricConnectionRemainder.connectionCoefficient G c i hBU u v U V d hpositiveV hr
local notation "Ke" => GeometricMetricSecondForcingEstimate.forcingCoefficient G c i hBU u v U V
local notation "K" => GeometricMetricGeneratorEstimate.coefficient G c i hBU u v U V d hpositiveV hr
local notation "H" => GeometricMetricSecondForcingEstimate.h1Energy G c i hBU u v U V d hpositiveU hpositiveV hr
local notation "Fδ" => GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V

theorem signed_integral_eq {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ τ in Icc 0 t,signed τ)=(-2)*(∫ τ in Icc 0 t,D τ)+
      2*(∫ τ in Icc 0 t,J τ)-4*(∫ τ in Icc 0 t,cut τ) := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hD := (GeometricPhysicalCurvatureForcingDissipation.dissipation_integrable G c i hBU u v U V d).mono_set hs
  have hJ := (GeometricMetricConnectionRemainder.connection_integrable G c i hBU u v U V d hpositiveV hr).mono_set hs
  have hC := (GeometricMetricCutoffRemainder.cutoff_integrable G c i hBU u v U V d).mono_set hs
  change (∫ τ in Icc 0 t,((fun x => (-2)*D x)+(fun x => 2*J x)) τ-4*cut τ)=_
  rw [integral_sub ((hD.const_mul (-2)).add (hJ.const_mul 2)) (hC.const_mul 4)]
  simp only [Pi.add_apply]
  rw [integral_add (hD.const_mul (-2)) (hJ.const_mul 2),integral_const_mul,integral_const_mul,integral_const_mul]

theorem signed_forcing_prefix_le {ε : ℝ} (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ τ in Icc 0 t,signed τ)≤(-2+2*ε)*(∫ τ in Icc 0 t,D τ)+
      (Cj/ε)*(∫ τ in Icc 0 t,Kj τ)+(Cc/ε)*∫ τ in Icc 0 t,‖Fδ τ‖^2 := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hJ := (GeometricMetricConnectionRemainder.connection_integrable G c i hBU u v U V d hpositiveV hr).mono_set hs
  have hC := (GeometricMetricCutoffRemainder.cutoff_integrable G c i hBU u v U V d).mono_set hs
  have hJn : (∫ τ in Icc 0 t,J τ)≤∫ τ in Icc 0 t,‖J τ‖ := integral_mono_ae hJ hJ.norm
    (Eventually.of_forall (fun τ => by simpa only [Real.norm_eq_abs] using le_abs_self (J τ)))
  have hCn : -(∫ τ in Icc 0 t,cut τ)≤∫ τ in Icc 0 t,‖cut τ‖ := by
    have he := integral_mono_ae hC.neg hC.norm
      (Eventually.of_forall (fun τ => by simpa only [Pi.neg_apply,Real.norm_eq_abs] using neg_le_abs (cut τ)))
    simpa only [Pi.neg_apply,integral_neg] using he
  have hj := GeometricMetricConnectionRemainder.integrated_connection_young G c i hBU u v U V d hpositiveV hr hε ht
  have hc := GeometricMetricCutoffRemainder.integrated_cutoff_young G c i hBU u v U V d hε ht
  rw [signed_integral_eq G c i hBU u v U V d hpositiveV hr ht]
  linarith

theorem energy_le {εf εh εs : ℝ} (hεf : 0<εf) (hεh : 0<εh) (hεs : 0<εs)
    {t : ℝ} (ht : t∈Icc 0 T) :
    E t+(2-2*εf)*(∫ τ in Icc 0 t,D τ)≤
      εh*(∫ τ in Icc 0 t,H τ)+εs*(∫ τ in Icc 0 t,‖ConstructedGeneratorDifferenceFields.gradient U V τ‖^2)+
      (Cj/εf)*(∫ τ in Icc 0 t,Kj τ)+(Cc/εf)*(∫ τ in Icc 0 t,‖Fδ τ‖^2)+
      (Ce/εh)*(∫ τ in Icc 0 t,Ke τ)+(Cg/εs)*∫ τ in Icc 0 t,K τ*E τ := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hE := (GeometricPhysicalCurvatureMetricRateSplit.errorRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs
  have hEn : (∫ τ in Icc 0 t,err τ)≤∫ τ in Icc 0 t,‖err τ‖ := integral_mono_ae hE hE.norm
    (Eventually.of_forall (fun τ => by simpa only [Real.norm_eq_abs] using le_abs_self (err τ)))
  have he := GeometricMetricGeneratorEstimate.energy_le_with_reaction_bound G c i hBU u v U V d hpositiveU hpositiveV hr hεs ht
  have hf := signed_forcing_prefix_le G c i hBU u v U V d hpositiveV hr hεf ht
  have hh := GeometricMetricSecondForcingEstimate.integrated_error_young G c i hBU u v U V d hpositiveU hpositiveV hr hεh ht
  linarith

end
end YangMillsUniqueness.Geometry.GeometricMetricForcingRemainderEnergy
