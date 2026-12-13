import YangMillsUniqueness.Geometry.GeometricSelectedOverlapGeneratorSource
import YangMillsUniqueness.Geometry.GeometricOpenRelativeOverlapTime

/-! The actual selected derivative endpoint error retains its CAUSAL
generator-gradient history at the SAME current time. The constructed
coefficient has genuine strict-prefix L1. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedDerivativeEndpointCausal
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "Gsum" => GeometricFiniteHodgeEnergy.selectedGradientSum G c u v hT cap orbitU orbitV hcap
variable (a b : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV
    (GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV a) b).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "UL" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)
local notation "UR" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected a)
local notation "OF" => GeometricPointDataWeightedEnergy.orbits G c u v orbitU orbitV
local notation "Csource" => GeometricSelectedOverlapGeneratorSource.constant G c u v hT cap hcap orbitU orbitV a b hne

def coefficient (t : ℝ) : ℝ := GeometricOpenOverlapTime.coefficient G c o
  (selected b).ball.inside hwL flow UL OF (selected b).ball.positive t

def endpointError (t : ℝ) : ℝ := GeometricOpenRelativeOverlapTime.overlapError G c o
  (selected b).ball.inside (selected a).ball.inside hwL hwR flow UL UR OF (selected b).ball.positive t

def history (t : ℝ) : ℝ := ∫ s in Icc 0 t,Gsum s

def causalCoefficient (t : ℝ) : ℝ := 128*Csource*
  (t*coefficient G c u v hT cap hcap orbitU orbitV a b hne t)

theorem history_nonneg (t : ℝ) : 0≤history G c u v hT cap hcap orbitU orbitV t := by
  apply integral_nonneg_of_ae
  exact Eventually.of_forall (fun s=>GeometricSelectedOverlapGeneratorSource.gradientSum_nonneg G c u v hT cap hcap orbitU orbitV s)

theorem history_continuousOn :
    ContinuousOn (history G c u v hT cap hcap orbitU orbitV) (Icc 0 T) :=
  intervalIntegral.continuousOn_primitive_Icc
    (GeometricSelectedOverlapGeneratorSource.gradientSum_integrable G c u v hT cap hcap orbitU orbitV)

theorem causalCoefficient_nonneg {t : ℝ} (ht : 0≤t) :
    0≤causalCoefficient G c u v hT cap hcap orbitU orbitV a b hne t :=
  mul_nonneg (mul_nonneg (by norm_num)
    (GeometricSelectedOverlapGeneratorSource.constant_nonneg G c u v hT cap hcap orbitU orbitV a b hne))
    (mul_nonneg ht (GeometricOpenOverlapTime.coefficient_nonneg G c o
      (selected b).ball.inside hwL flow UL OF (selected b).ball.positive t))

theorem endpointEnergy_le_source {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricOpenOverlapTime.endpointEnergy G c o (selected b).ball.inside (selected a).ball.inside
      hwL hwR flow UL UR t≤8*t*(∫ s in Icc 0 t,
        GeometricSelectedOverlapGeneratorSource.source G c u v hT cap hcap orbitU orbitV a b hne s) :=
  ConstructedChartOverlapEndpointTime.energy_le_source
    (GeometricCurvatureOverlapEnergy.region G c o)
    (GeometricCurvatureOverlapEnergy.region_image G c o hwL hwR)
    (GeometricCurvatureOverlapEnergy.outputs G c (selected b).ball.inside (selected a).ball.inside flow UL UR)
    (GeometricCurvatureOverlapEnergy.transition G c o)
    (GeometricCurvatureOverlapEnergy.transition_stronglyMeasurable G c o)
    (GeometricCurvatureOverlapEnergy.transition_mem G c o) ht

theorem endpointError_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    endpointError G c u v hT cap hcap orbitU orbitV a b hne t≤
      causalCoefficient G c u v hT cap hcap orbitU orbitV a b hne t*
        history G c u v hT cap hcap orbitU orbitV t := by
  have hE := endpointEnergy_le_source G c u v hT cap hcap orbitU orbitV a b hne ht
  have hS := GeometricSelectedOverlapGeneratorSource.source_integral_le G c u v hT cap hcap orbitU orbitV a b hne ht
  have hΛ := GeometricOpenOverlapTime.coefficient_nonneg G c o (selected b).ball.inside hwL flow UL OF (selected b).ball.positive t
  have hEt := hE.trans (mul_le_mul_of_nonneg_left hS (mul_nonneg (by norm_num) ht.1))
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEt hΛ) (by norm_num : (0 : ℝ)≤16)
  change endpointError G c u v hT cap hcap orbitU orbitV a b hne t≤_ at he
  exact he.trans_eq (by unfold causalCoefficient history coefficient;ring)

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem causalCoefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (causalCoefficient G c u v hT cap hcap orbitU orbitV a b hne) (Icc 0 τ) volume :=
  (GeometricOpenOverlapTime.weighted_coefficient_integrable G c o (selected b).ball.inside hwL
    flow UL OF hJoint (selected b).ball.positive hτ0 hτT).const_mul _

include hJoint in
theorem causalProduct_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t=>causalCoefficient G c u v hT cap hcap orbitU orbitV a b hne t*
      history G c u v hT cap hcap orbitU orbitV t) (Icc 0 τ) volume :=
  (causalCoefficient_integrable G c u v hT cap hcap orbitU orbitV a b hne hJoint hτ0 hτT).mul_continuousOn
    ((history_continuousOn G c u v hT cap hcap orbitU orbitV).mono
      (Icc_subset_Icc_right hτT.le)) isCompact_Icc

include hJoint in
theorem endpointError_integral_le_causal {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,endpointError G c u v hT cap hcap orbitU orbitV a b hne s)≤
      ∫ s in Icc 0 t,causalCoefficient G c u v hT cap hcap orbitU orbitV a b hne s*
        history G c u v hT cap hcap orbitU orbitV s :=
  integral_mono_ae
    (GeometricOpenRelativeOverlapTime.overlapError_integrable G c o
      (selected b).ball.inside (selected a).ball.inside hwL hwR flow UL UR OF hJoint (selected b).ball.positive hτ0 hτT ht)
    ((causalProduct_integrable G c u v hT cap hcap orbitU orbitV a b hne hJoint hτ0 hτT).mono_set
      (Icc_subset_Icc_right ht.2))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs=>
      endpointError_le_causal G c u v hT cap hcap orbitU orbitV a b hne (t := s) ⟨hs.1,hs.2.trans (ht.2.trans hτT.le)⟩)

end
end YangMillsUniqueness.Geometry.GeometricSelectedDerivativeEndpointCausal
