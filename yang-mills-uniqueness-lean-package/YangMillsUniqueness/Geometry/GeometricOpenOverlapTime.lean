import YangMillsUniqueness.Geometry.GeometricCurvatureOverlapEnergy
import YangMillsUniqueness.Geometry.GeometricChartCriticalTimeIntegrable
import YangMillsUniqueness.Analysis.ConstructedChartOverlapEndpointTime

/-! Actual weighted endpoint products on an arbitrary genuine WHOLE
physical overlap, with the literal same-chart critical coefficient. -/
namespace YangMillsUniqueness.Geometry.GeometricOpenOverlapTime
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
local notation "μ" => domainMeasure o.U
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local instance finite_overlap : IsFiniteMeasure (domainMeasure o.U) := o.leftWindow.source_finite

local notation "R" => GeometricCurvatureOverlapEnergy.region G c o
local notation "hR" => GeometricCurvatureOverlapEnergy.region_image G c o hwL hwR
local notation "O" => GeometricCurvatureOverlapEnergy.outputs G c hBL hBR u U V
local notation "K" => GeometricCurvatureOverlapEnergy.transition G c o
local notation "hmK" => GeometricCurvatureOverlapEnergy.transition_stronglyMeasurable G c o
local notation "hGK" => GeometricCurvatureOverlapEnergy.transition_mem G c o
local notation "hSmooth" => GeometricCurvatureOverlapEnergy.leftSmooth G c o

def endpointEnergy (t : ℝ) : ℝ :=
  ConstructedChartOverlapEndpointTime.energy R hR O K hmK hGK t

def source (t : ℝ) : ℝ := ConstructedChartOverlapEndpointTime.source R O t

theorem endpointEnergy_measurable :
    Measurable (endpointEnergy G c o hBL hBR hwL hwR u U V) :=
  ConstructedChartOverlapEndpointTime.energy_measurable R hR O K hmK hGK

theorem source_integrable : IntegrableOn (source G c o hBL hBR u U V) (Icc 0 T) volume :=
  ConstructedChartOverlapEndpointTime.source_integrable R O

variable
  (orbitF : ∀ k : Fin 2,∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c (u k) i)
  (hJoint : UniformParentJointSourceRealization.Joint G c (u 0) (u 1) (orbitF 0) (orbitF 1))
  (hrL : 0<rL)

set_option linter.defProp false in
def positive (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL (u 1) t) :=
  GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c (u 0) (u 1) (orbitF 0) (orbitF 1) true
    i hBL t ht
local notation "hp" => positive G c hBL u orbitF

def coefficient (t : ℝ) : ℝ :=
  ConstructedHigherCurvatureChartTime.energy (U 1) hp hrL wL hSmooth hwL t

theorem coefficient_nonneg (t : ℝ) : 0≤coefficient G c o hBL hwL u U orbitF hrL t :=
  GeometricChartCriticalTimeIntegrable.coefficient_nonneg G c (u 0) (u 1) hT true i hBL
    (U 1) hp hrL wL hSmooth hwL t

theorem coefficient_stronglyMeasurable :
    StronglyMeasurable (coefficient G c o hBL hwL u U orbitF hrL) :=
  ConstructedHigherCurvatureChartTime.energy_stronglyMeasurable (U 1) hp hrL wL hSmooth hwL

include hJoint in
theorem weighted_coefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t=>t*coefficient G c o hBL hwL u U orbitF hrL t) (Icc 0 τ) volume :=
  GeometricChartCriticalTimeIntegrable.weighted_coefficient_integrable G c (u 0) (u 1) hT
    (orbitF 0) (orbitF 1) hJoint true i hBL (U 1) hp hrL wL hSmooth hwL hτ0 hτT

include hJoint in
theorem weighted_endpoint_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (fun s=>coefficient G c o hBL hwL u U orbitF hrL s*
      endpointEnergy G c o hBL hBR hwL hwR u U V s) (Icc 0 t) volume ∧
      (∫ s in Icc 0 t,coefficient G c o hBL hwL u U orbitF hrL s*
        endpointEnergy G c o hBL hBR hwL hwR u U V s)≤
      8*(∫ s in Icc 0 t,source G c o hBL hBR u U V s)*
        (∫ s in Icc 0 t,s*coefficient G c o hBL hwL u U orbitF hrL s) :=
  ConstructedChartOverlapEndpointTime.weighted_integral_le R hR O K hmK hGK
    ⟨hτ0.le,hτT.le⟩ ht
    (fun s _=>coefficient_nonneg G c o hBL hwL u U orbitF hrL s)
    (coefficient_stronglyMeasurable G c o hBL hwL u U orbitF hrL).aestronglyMeasurable
    (weighted_coefficient_integrable G c o hBL hwL u U orbitF hJoint hrL hτ0 hτT)

end
end YangMillsUniqueness.Geometry.GeometricOpenOverlapTime
