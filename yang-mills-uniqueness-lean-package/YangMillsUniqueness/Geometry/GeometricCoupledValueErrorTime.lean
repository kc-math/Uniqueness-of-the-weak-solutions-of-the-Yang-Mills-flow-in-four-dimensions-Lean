import YangMillsUniqueness.Geometry.GeometricWeightedCriticalProduct
import YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlapTime

/-! The ACTUAL external connection-error coefficient times the SAME
weighted VALUE endpoint error has genuine time control. Its weighted
coefficient product is derived, never inferred from L1 times L1. -/
namespace YangMillsUniqueness.Geometry.GeometricCoupledValueErrorTime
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
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches j).U)
  (hwL : o.leftWindow.image⊆ball bL rL) (hwR : o.rightWindow.image⊆ball bR rR)
  {T : ℝ} {z : Initial G c} (u : Fin 2 → Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : ∀ k,GeometricBallTemporalCoulomb.Output G c i hBL (u k) hT PL)
  (V : ∀ k,GeometricBallTemporalCoulomb.Output G c j hBR (u k) hT PR)
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "hSmooth" => GeometricCurvatureOverlapEnergy.leftSmooth G c o
local notation "R" => GeometricCurvatureOverlapEnergy.region G c o
local notation "hR" => GeometricCurvatureOverlapEnergy.region_image G c o hwL hwR
local notation "O" => GeometricCurvatureOverlapEnergy.outputs G c hBL hBR u U V
local notation "K" => GeometricCurvatureOverlapEnergy.transition G c o
local notation "hmK" => GeometricCurvatureOverlapEnergy.transition_stronglyMeasurable G c o
local notation "hGK" => GeometricCurvatureOverlapEnergy.transition_mem G c o
local notation "endpointE" => GeometricOpenOverlapTime.endpointEnergy G c o hBL hBR hwL hwR u U V
local notation "P" => GeometricOpenOverlapTime.source G c o hBL hBR u U V

variable (orbitF : ∀ k : Fin 2,∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c (u k) i)
  (hrL : 0<rL)
  (hJoint : UniformParentJointSourceRealization.Joint G c (u 0) (u 1) (orbitF 0) (orbitF 1))
  (dI : Index G c) {bD : Domain} {rD : ℝ}
  (hBD : ball bD rD⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) dI).U)
local notation "hpL" => GeometricOpenOverlapTime.positive G c hBL u orbitF
local notation "Λv" => GeometricWeightedCurvatureOverlapTime.curvatureCoefficient G c o hBL hwL u U orbitF hrL
local notation "Ev" => GeometricWeightedCurvatureOverlapTime.valueError G c o hBL hBR hwL hwR u U V orbitF hrL

set_option linter.defProp false in
def positiveD (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bD
      (GeometricPhysicalBallPath.connectionPath G c dI hBD (u 1) t) :=
  GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c (u 0) (u 1) (orbitF 0) (orbitF 1) true dI hBD t ht
local notation "hpD" => positiveD G c u orbitF dI hBD

variable {PD : DiscreteRelativeGenerator.Node G bD rD}
  (OD : GeometricBallTemporalCoulomb.Output G c dI hBD (u 1) hT PD)
  (hrD : 0<rD) (wD : C2ChartCoefficients.Window2)
  (hSmoothD : ContDiffOn ℝ (⊤ : ℕ∞) wD.chart wD.chart.source) (hwD : wD.toWindow.image⊆ball bD rD)
local notation "cD" => GeometricChartConnectionCurvatureError.coefficient OD hpD hrD wD hSmoothD hwD

def coupledCoefficient (t : ℝ) : ℝ := cD t*Λv t

theorem coupledCoefficient_nonneg (t : ℝ) :
    0≤coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD t :=
  mul_nonneg (GeometricChartConnectionCurvatureError.coefficient_nonneg OD hpD hrD wD hSmoothD hwD t)
    (GeometricWeightedCurvatureOverlapTime.curvatureCoefficient_nonneg G c o hBL hwL u U orbitF hrL t)

theorem coupledCoefficient_stronglyMeasurable :
    StronglyMeasurable (coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD) := by
  have hD : StronglyMeasurable cD := stronglyMeasurable_const.mul
    (GeometricCurvatureCriticalTime.energy_stronglyMeasurable OD hpD hrD wD hSmoothD hwD)
  exact hD.mul (GeometricWeightedCurvatureOverlapTime.curvatureCoefficient_stronglyMeasurable G c o hBL hwL u U orbitF hrL)

include hJoint in
theorem weighted_coupledCoefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD t)
      (Icc 0 τ) volume := by
  have hi := GeometricWeightedCriticalProduct.weighted_connection_curvature_product_integrable G c (u 0) (u 1) hT
    (orbitF 0) (orbitF 1) hJoint dI hBD OD hpD hrD wD hSmoothD hwD
    i hBL (U 1) hpL hrL wL hSmooth hwL hτ0 hτT
  simpa only [coupledCoefficient,GeometricWeightedCurvatureOverlapTime.curvatureCoefficient,mul_assoc] using hi

include hJoint in
theorem weighted_endpoint_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (fun s => coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD s*endpointE s)
      (Icc 0 t) volume ∧
    (∫ s in Icc 0 t,coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD s*endpointE s)≤
      8*(∫ s in Icc 0 t,P s)*
        (∫ s in Icc 0 t,s*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD s) :=
  ConstructedChartOverlapEndpointTime.weighted_integral_le R hR O K hmK hGK ⟨hτ0.le,hτT.le⟩ ht
    (fun s _ => coupledCoefficient_nonneg G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD s)
    (coupledCoefficient_stronglyMeasurable G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD).aestronglyMeasurable
    (weighted_coupledCoefficient_integrable G c o hBL hwL u U orbitF hrL hJoint dI hBD OD hrD wD hSmoothD hwD hτ0 hτT)

def coupledValueError (t : ℝ) : ℝ := cD t*Ev t

theorem coupledValueError_eq (t : ℝ) :
    coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD hrD wD hSmoothD hwD t=
      8*(coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD t*endpointE t) := by
  unfold coupledValueError GeometricWeightedCurvatureOverlapTime.valueError coupledCoefficient
  ring

theorem coupledValueError_nonneg (t : ℝ) :
    0≤coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD hrD wD hSmoothD hwD t :=
  mul_nonneg (GeometricChartConnectionCurvatureError.coefficient_nonneg OD hpD hrD wD hSmoothD hwD t)
    (GeometricWeightedCurvatureOverlapTime.valueError_nonneg G c o hBL hBR hwL hwR u U V orbitF hrL t)

include hJoint in
theorem coupledValueError_integrable {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD hrD wD hSmoothD hwD)
      (Icc 0 t) volume := by
  apply ((weighted_endpoint_integral_le G c o hBL hBR hwL hwR u U V orbitF hrL hJoint dI hBD OD hrD wD hSmoothD hwD hτ0 hτT ht).1.const_mul 8).congr
  exact Eventually.of_forall (fun s => (coupledValueError_eq G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD hrD wD hSmoothD hwD s).symm)

include hJoint in
theorem coupledValueError_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD hrD wD hSmoothD hwD s)≤
      64*(∫ s in Icc 0 t,P s)*
        (∫ s in Icc 0 t,s*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD s) := by
  have hb := (weighted_endpoint_integral_le G c o hBL hBR hwL hwR u U V orbitF hrL hJoint dI hBD OD hrD wD hSmoothD hwD hτ0 hτT ht).2
  calc
    _ = 8*(∫ s in Icc 0 t,coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD s*endpointE s) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (coupledValueError_eq G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD hrD wD hSmoothD hwD)
    _ ≤ 8*(8*(∫ s in Icc 0 t,P s)*(∫ s in Icc 0 t,s*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD hrD wD hSmoothD hwD s)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

variable {a : Domain} (χ : ContDiffBump a)

theorem weighted_native_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    cD t*‖GeometricWeightedCurvatureOverlap.rightTensor G c o hBR hwR u V χ 1 t-
      GeometricWeightedCurvatureOverlap.rightTensor G c o hBR hwR u V χ 0 t‖^2≤
      cD t*(2*(GeometricCurvatureOverlapEnergy.leftPullNorm G c o hwL)^2*
        ‖SmoothBallMultiplier.multiply bL rL χ χ.continuous
          (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)‖^2)+
      coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD hrD wD hSmoothD hwD t := by
  have he := mul_le_mul_of_nonneg_left
    (GeometricWeightedCurvatureOverlapTime.native_energy_le G c o hBL hBR hwL hwR u U V orbitF hrL χ hrR t ht)
    (GeometricChartConnectionCurvatureError.coefficient_nonneg OD hpD hrD wD hSmoothD hwD t)
  simpa only [mul_add,coupledValueError] using he

end
end YangMillsUniqueness.Geometry.GeometricCoupledValueErrorTime
