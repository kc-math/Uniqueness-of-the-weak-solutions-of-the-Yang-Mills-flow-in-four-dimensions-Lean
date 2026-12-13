import YangMillsUniqueness.Geometry.GeometricWeightedCriticalProduct
import YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlapTime
import YangMillsUniqueness.Geometry.GeometricGeneratorDifferenceEstimate

/-! The literal actual generator weight times the SAME weighted VALUE
endpoint error has genuine time control. The weighted curvature-critical
factor is bounded by actual source energy; the generator weight is L1. -/
namespace YangMillsUniqueness.Geometry.GeometricGeneratorValueErrorTime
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

variable {PD : DiscreteRelativeGenerator.Node G bD rD}
  (OD : GeometricBallTemporalCoulomb.Output G c dI hBD (u 1) hT PD)
local notation "gD" => GeometricGeneratorDifferenceEstimate.weight G c dI hBD (u 1) OD

def coupledCoefficient (t : ℝ) : ℝ := gD t*Λv t

theorem coupledCoefficient_nonneg (t : ℝ) :
    0≤coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD t :=
  mul_nonneg (GeometricGeneratorDifferenceEstimate.weight_nonneg G c dI hBD (u 1) OD t)
    (GeometricWeightedCurvatureOverlapTime.curvatureCoefficient_nonneg G c o hBL hwL u U orbitF hrL t)

theorem coupledCoefficient_aestronglyMeasurable {τ : ℝ} (hτT : τ≤T) :
    AEStronglyMeasurable (coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD)
      (volume.restrict (Icc 0 τ)) := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := fun _ hx => ⟨hx.1,hx.2.trans hτT⟩
  have hg := (GeometricGeneratorDifferenceEstimate.weight_integrable G c dI hBD (u 1) OD).mono_set hsub
  exact hg.aestronglyMeasurable.mul
    (GeometricWeightedCurvatureOverlapTime.curvatureCoefficient_stronglyMeasurable G c o hBL hwL u U orbitF hrL).aestronglyMeasurable

include hJoint in
theorem weighted_coupledCoefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD t) (Icc 0 τ) volume := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := fun _ hx => ⟨hx.1,(hx.2.trans_lt hτT).le⟩
  have hg := (GeometricGeneratorDifferenceEstimate.weight_integrable G c dI hBD (u 1) OD).mono_set hsub
  let C := GeometricWeightedCriticalProduct.weightedBound G c (u 0) (u 1) hT (orbitF 0) (orbitF 1) hJoint i hBL wL hτ0 hτT
  have hm : AEStronglyMeasurable (fun t => t*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD t)
      (volume.restrict (Icc 0 τ)) := stronglyMeasurable_id.aestronglyMeasurable.mul
    (coupledCoefficient_aestronglyMeasurable G c o hBL hwL u U orbitF hrL dI hBD OD hτT.le)
  apply (hg.const_mul C).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hg0 := GeometricGeneratorDifferenceEstimate.weight_nonneg G c dI hBD (u 1) OD t
  have hc0 := GeometricWeightedCurvatureOverlapTime.curvatureCoefficient_nonneg G c o hBL hwL u U orbitF hrL t
  have hb := GeometricWeightedCriticalProduct.weighted_energy_le_bound G c (u 0) (u 1) hT (orbitF 0) (orbitF 1) hJoint
    i hBL (U 1) hpL hrL wL hSmooth hwL hτ0 hτT ht
  change t*Λv t≤C at hb
  rw [Real.norm_of_nonneg (mul_nonneg ht.1 (coupledCoefficient_nonneg G c o hBL hwL u U orbitF hrL dI hBD OD t))]
  change t*(gD t*Λv t)≤C*gD t
  calc
    _ = (t*Λv t)*gD t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hg0

include hJoint in
theorem weighted_coupledCoefficient_integral_le {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    (∫ t in Icc 0 τ,t*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD t)≤
      GeometricWeightedCriticalProduct.weightedBound G c (u 0) (u 1) hT (orbitF 0) (orbitF 1) hJoint i hBL wL hτ0 hτT*
        (∫ t in Icc 0 τ,gD t) := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := fun _ hx => ⟨hx.1,(hx.2.trans_lt hτT).le⟩
  have hg := (GeometricGeneratorDifferenceEstimate.weight_integrable G c dI hBD (u 1) OD).mono_set hsub
  let C := GeometricWeightedCriticalProduct.weightedBound G c (u 0) (u 1) hT (orbitF 0) (orbitF 1) hJoint i hBL wL hτ0 hτT
  calc
    _ ≤ ∫ t in Icc 0 τ,C*gD t := by
      apply integral_mono_ae
        (weighted_coupledCoefficient_integrable G c o hBL hwL u U orbitF hrL hJoint dI hBD OD hτ0 hτT)
        (hg.const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hb := GeometricWeightedCriticalProduct.weighted_energy_le_bound G c (u 0) (u 1) hT (orbitF 0) (orbitF 1) hJoint
        i hBL (U 1) hpL hrL wL hSmooth hwL hτ0 hτT ht
      change t*Λv t≤C at hb
      change t*(gD t*Λv t)≤C*gD t
      calc
        _ = (t*Λv t)*gD t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hb (GeometricGeneratorDifferenceEstimate.weight_nonneg G c dI hBD (u 1) OD t)
    _ = _ := integral_const_mul C _

include hJoint in
theorem weighted_endpoint_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (fun s => coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD s*endpointE s)
      (Icc 0 t) volume ∧
    (∫ s in Icc 0 t,coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD s*endpointE s)≤
      8*(∫ s in Icc 0 t,P s)*
        (∫ s in Icc 0 t,s*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD s) :=
  ConstructedChartOverlapEndpointTime.weighted_integral_le R hR O K hmK hGK ⟨hτ0.le,hτT.le⟩ ht
    (fun s _ => coupledCoefficient_nonneg G c o hBL hwL u U orbitF hrL dI hBD OD s)
    (coupledCoefficient_aestronglyMeasurable G c o hBL hwL u U orbitF hrL dI hBD OD hτT.le)
    (weighted_coupledCoefficient_integrable G c o hBL hwL u U orbitF hrL hJoint dI hBD OD hτ0 hτT)

def coupledValueError (t : ℝ) : ℝ := gD t*Ev t

theorem coupledValueError_eq (t : ℝ) :
    coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD t=
      8*(coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD t*endpointE t) := by
  unfold coupledValueError GeometricWeightedCurvatureOverlapTime.valueError coupledCoefficient
  ring

theorem coupledValueError_nonneg (t : ℝ) :
    0≤coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD t :=
  mul_nonneg (GeometricGeneratorDifferenceEstimate.weight_nonneg G c dI hBD (u 1) OD t)
    (GeometricWeightedCurvatureOverlapTime.valueError_nonneg G c o hBL hBR hwL hwR u U V orbitF hrL t)

include hJoint in
theorem coupledValueError_integrable {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD)
      (Icc 0 t) volume := by
  apply ((weighted_endpoint_integral_le G c o hBL hBR hwL hwR u U V orbitF hrL hJoint dI hBD OD hτ0 hτT ht).1.const_mul 8).congr
  exact Eventually.of_forall (fun s => (coupledValueError_eq G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD s).symm)

include hJoint in
theorem coupledValueError_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD s)≤
      64*(∫ s in Icc 0 t,P s)*
        (∫ s in Icc 0 t,s*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD s) := by
  have hb := (weighted_endpoint_integral_le G c o hBL hBR hwL hwR u U V orbitF hrL hJoint dI hBD OD hτ0 hτT ht).2
  calc
    _ = 8*(∫ s in Icc 0 t,coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD s*endpointE s) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (coupledValueError_eq G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD)
    _ ≤ 8*(8*(∫ s in Icc 0 t,P s)*(∫ s in Icc 0 t,s*coupledCoefficient G c o hBL hwL u U orbitF hrL dI hBD OD s)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

variable {a : Domain} (χ : ContDiffBump a)

theorem weighted_native_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    gD t*‖GeometricWeightedCurvatureOverlap.rightTensor G c o hBR hwR u V χ 1 t-
      GeometricWeightedCurvatureOverlap.rightTensor G c o hBR hwR u V χ 0 t‖^2≤
      gD t*(2*(GeometricCurvatureOverlapEnergy.leftPullNorm G c o hwL)^2*
        ‖SmoothBallMultiplier.multiply bL rL χ χ.continuous
          (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)‖^2)+
      coupledValueError G c o hBL hBR hwL hwR u U V orbitF hrL dI hBD OD t := by
  have he := mul_le_mul_of_nonneg_left
    (GeometricWeightedCurvatureOverlapTime.native_energy_le G c o hBL hBR hwL hwR u U V orbitF hrL χ hrR t ht)
    (GeometricGeneratorDifferenceEstimate.weight_nonneg G c dI hBD (u 1) OD t)
  simpa only [mul_add,coupledValueError] using he

end
end YangMillsUniqueness.Geometry.GeometricGeneratorValueErrorTime
