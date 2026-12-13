import YangMillsUniqueness.Geometry.GeometricMetricForcingRemainderEnergy
import YangMillsUniqueness.Geometry.GeometricPhysicalLocalizedHodge

/-! The first curvature-H1 absorption retains the SAME physical cutoff
energy, negative metric forcing dissipation and all larger-region errors.
This arithmetic is separate from the remaining generator absorption. -/

namespace YangMillsUniqueness.Geometry.GeometricHodgeEnergyAbsorption
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

def parameter (C : ℝ) : ℝ := 1/(2*(C+1))

theorem parameter_pos {C : ℝ} (hC : 0≤C) : 0<parameter C := by
  unfold parameter
  positivity

theorem parameter_mul_le {C : ℝ} (hC : 0≤C) : parameter C*C≤(1/2 : ℝ) := by
  have hp := parameter_pos hC
  have hd : 2*(C+1)≠0 := ne_of_gt (by positivity)
  have he : parameter C*(2*(C+1))=1 := div_mul_cancel₀ 1 hd
  nlinarith

theorem absorb {C E D H R A : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hH : H≤C*D+R) (hE : E+(3/2 : ℝ)*D≤parameter C*H+A) :
    E+D≤parameter C*R+A := by
  have hh := mul_le_mul_of_nonneg_left hH (parameter_pos hC).le
  have hd := mul_le_mul_of_nonneg_right (parameter_mul_le hC) hD
  nlinarith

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

local notation "d₁" => GeometricPhysicalHodgeCutoffData.datum G c i hBU u v U V d
local notation "CD" => GeometricPhysicalLocalizedHodge.dissipationConstant G c i hBU u v U V d
local notation "E" => GeometricPhysicalCurvatureMetricEnergy.energy G c i hBU u v U V d₁
local notation "D" => GeometricPhysicalCurvatureForcingDissipation.dissipation G c i hBU u v U V d₁
local notation "Cj" => GeometricMetricConnectionRemainder.constant G c i hBU
local notation "Cc" => GeometricMetricCutoffRemainder.constant G c i hBU u v U V d₁
local notation "Ce" => GeometricMetricSecondForcingEstimate.constant G c i hBU u v U V d₁
local notation "Cg" => GeometricMetricGeneratorEstimate.comparisonConstant G c i hBU u v U V d₁
local notation "Ke" => GeometricMetricSecondForcingEstimate.forcingCoefficient G c i hBU u v U V
local notation "Fδ" => GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V

def epsilonH : ℝ := parameter CD

theorem epsilonH_pos : 0<epsilonH G c i hBU u v U V d :=
  parameter_pos (GeometricPhysicalLocalizedHodge.dissipationConstant_nonneg G c i hBU u v U V d)

theorem epsilonH_mul_le : epsilonH G c i hBU u v U V d*CD≤(1/2 : ℝ) :=
  parameter_mul_le (GeometricPhysicalLocalizedHodge.dissipationConstant_nonneg G c i hBU u v U V d)

theorem dissipation_prefix_nonneg (t : ℝ) : 0≤∫ τ in Icc 0 t,D τ :=
  integral_nonneg (fun τ => GeometricPhysicalCurvatureForcingDissipation.dissipation_nonneg
    G c i hBU u v U V d₁ τ)

variable (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)
local notation "εh" => epsilonH G c i hBU u v U V d
local notation "H" => GeometricMetricSecondForcingEstimate.h1Energy G c i hBU u v U V d₁ hpositiveU hpositiveV hr
local notation "R" => GeometricPhysicalLocalizedHodge.remainder G c i hBU u v U V d hpositiveV hr
local notation "Kj" => GeometricMetricConnectionRemainder.connectionCoefficient G c i hBU u v U V d₁ hpositiveV hr
local notation "K" => GeometricMetricGeneratorEstimate.coefficient G c i hBU u v U V d₁ hpositiveV hr

include hpositiveU in
theorem energy_le {εs : ℝ} (hεs : 0<εs) {t : ℝ} (ht : t∈Icc 0 T) :
    E t+(∫ τ in Icc 0 t,D τ)≤
      εs*(∫ τ in Icc 0 t,‖ConstructedGeneratorDifferenceFields.gradient U V τ‖^2)+
      εh*(∫ τ in Icc 0 t,R τ)+
      4*Cj*(∫ τ in Icc 0 t,Kj τ)+4*Cc*(∫ τ in Icc 0 t,‖Fδ τ‖^2)+
      (Ce/εh)*(∫ τ in Icc 0 t,Ke τ)+(Cg/εs)*∫ τ in Icc 0 t,K τ*E τ := by
  have hC := GeometricPhysicalLocalizedHodge.dissipationConstant_nonneg G c i hBU u v U V d
  have hεh := epsilonH_pos G c i hBU u v U V d
  have hD := dissipation_prefix_nonneg G c i hBU u v U V d t
  have hH := GeometricPhysicalLocalizedHodge.h1_prefix_le G c i hBU u v U V d
    hpositiveU hpositiveV hr ht
  have he := GeometricMetricForcingRemainderEnergy.energy_le G c i hBU u v U V d₁
    hpositiveU hpositiveV hr (εf := (1/4 : ℝ)) (by norm_num) hεh hεs ht
  let A : ℝ := εs*(∫ τ in Icc 0 t,‖ConstructedGeneratorDifferenceFields.gradient U V τ‖^2)+
    4*Cj*(∫ τ in Icc 0 t,Kj τ)+4*Cc*(∫ τ in Icc 0 t,‖Fδ τ‖^2)+
    (Ce/εh)*(∫ τ in Icc 0 t,Ke τ)+(Cg/εs)*∫ τ in Icc 0 t,K τ*E τ
  have he' : E t+(3/2 : ℝ)*(∫ τ in Icc 0 t,D τ)≤εh*(∫ τ in Icc 0 t,H τ)+A := by
    dsimp only [A]
    convert he using 1 <;> ring
  calc
    _ ≤ εh*(∫ τ in Icc 0 t,R τ)+A := absorb hC hD hH he'
    _ = _ := by dsimp only [A];ring

end
end YangMillsUniqueness.Geometry.GeometricHodgeEnergyAbsorption
