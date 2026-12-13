import YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlap
import YangMillsUniqueness.Geometry.GeometricCurvatureCriticalTime
import YangMillsUniqueness.Geometry.GeometricOpenOverlapTime

/-! The actual weighted-VALUE endpoint error has a derived time bound
without Joint. Its coefficient is the SAME curvature-critical L4 energy
with genuine UNWEIGHTED L1, not the higher derivative Lambda. -/
namespace YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlapTime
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
local notation "E" => GeometricOpenOverlapTime.endpointEnergy G c o hBL hBR hwL hwR u U V
local notation "P" => GeometricOpenOverlapTime.source G c o hBL hBR u U V
local notation "H" => GeometricCurvatureOverlapEnergy.endpoint G c o hBL hBR hwL hwR u U V

variable (orbitF : ∀ k : Fin 2,∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c (u k) i)
  (hrL : 0<rL)
local notation "hp" => GeometricOpenOverlapTime.positive G c hBL u orbitF

def curvatureCoefficient (t : ℝ) : ℝ :=
  GeometricCurvatureCriticalTime.energy (U 1) hp hrL wL hSmooth hwL t

theorem curvatureCoefficient_nonneg (t : ℝ) :
    0≤curvatureCoefficient G c o hBL hwL u U orbitF hrL t :=
  GeometricCurvatureCriticalTime.energy_nonneg (U 1) hp hrL wL hSmooth hwL t

theorem curvatureCoefficient_stronglyMeasurable :
    StronglyMeasurable (curvatureCoefficient G c o hBL hwL u U orbitF hrL) :=
  GeometricCurvatureCriticalTime.energy_stronglyMeasurable (U 1) hp hrL wL hSmooth hwL

theorem curvatureCoefficient_integrable :
    IntegrableOn (curvatureCoefficient G c o hBL hwL u U orbitF hrL) (Icc 0 T) volume :=
  GeometricCurvatureCriticalTime.energy_integrable G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
    true i hBL (U 1) hp hrL wL hSmooth hwL

theorem weighted_curvatureCoefficient_integrable {τ : ℝ} (hτT : τ≤T) :
    IntegrableOn (fun t => t*curvatureCoefficient G c o hBL hwL u U orbitF hrL t) (Icc 0 τ) volume := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := fun _ hx => ⟨hx.1,hx.2.trans hτT⟩
  have hi := (curvatureCoefficient_integrable G c o hBL hwL u U orbitF hrL).mono_set hsub
  simpa only [id_eq,mul_comm] using hi.mul_continuousOn
    (continuous_id : Continuous (fun t : ℝ => t)).continuousOn isCompact_Icc

theorem curvatureCoefficient_at (t : Icc (0 : ℝ) T) :
    curvatureCoefficient G c o hBL hwL u U orbitF hrL t=
      GeometricCurvatureOverlapEnergy.secondCriticalEnergy G c o hBL hwL u U hp hrL t := rfl

theorem endpointEnergy_at (t : Icc (0 : ℝ) T) : E t=‖H t‖^2 := by
  simp only [GeometricOpenOverlapTime.endpointEnergy,ConstructedChartOverlapEndpointTime.energy,
    ConstructedChartOverlapEndpointTime.family,GeometricCurvatureOverlapEnergy.endpoint,
    projIcc_of_mem hT.le t.property]

theorem weighted_endpoint_integral_le {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    IntegrableOn (fun s => curvatureCoefficient G c o hBL hwL u U orbitF hrL s*E s) (Icc 0 t) volume ∧
      (∫ s in Icc 0 t,curvatureCoefficient G c o hBL hwL u U orbitF hrL s*E s)≤
      8*(∫ s in Icc 0 t,P s)*(∫ s in Icc 0 t,s*curvatureCoefficient G c o hBL hwL u U orbitF hrL s) :=
  ConstructedChartOverlapEndpointTime.weighted_integral_le R hR O K hmK hGK hτ ht
    (fun s _ => curvatureCoefficient_nonneg G c o hBL hwL u U orbitF hrL s)
    (curvatureCoefficient_stronglyMeasurable G c o hBL hwL u U orbitF hrL).aestronglyMeasurable
    (weighted_curvatureCoefficient_integrable G c o hBL hwL u U orbitF hrL hτ.2)

def valueError (t : ℝ) : ℝ := 8*(curvatureCoefficient G c o hBL hwL u U orbitF hrL t*E t)

theorem valueError_at (t : Icc (0 : ℝ) T) : valueError G c o hBL hBR hwL hwR u U V orbitF hrL t=
    8*‖H t‖^2*GeometricCurvatureOverlapEnergy.secondCriticalEnergy G c o hBL hwL u U hp hrL t := by
  unfold valueError
  rw [curvatureCoefficient_at G c o hBL hwL u U orbitF hrL t,
    endpointEnergy_at G c o hBL hBR hwL hwR u U V t]
  ring

theorem valueError_nonneg (t : ℝ) : 0≤valueError G c o hBL hBR hwL hwR u U V orbitF hrL t := by
  have hc := curvatureCoefficient_nonneg G c o hBL hwL u U orbitF hrL t
  unfold valueError GeometricOpenOverlapTime.endpointEnergy ConstructedChartOverlapEndpointTime.energy
  exact mul_nonneg (by norm_num) (mul_nonneg hc (sq_nonneg _))

theorem valueError_integrable {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    IntegrableOn (valueError G c o hBL hBR hwL hwR u U V orbitF hrL) (Icc 0 t) volume :=
  (weighted_endpoint_integral_le G c o hBL hBR hwL hwR u U V orbitF hrL hτ ht).1.const_mul 8

theorem valueError_integral_le {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,valueError G c o hBL hBR hwL hwR u U V orbitF hrL s)≤
      64*(∫ s in Icc 0 t,P s)*(∫ s in Icc 0 t,s*curvatureCoefficient G c o hBL hwL u U orbitF hrL s) := by
  have hb := (weighted_endpoint_integral_le G c o hBL hBR hwL hwR u U V orbitF hrL hτ ht).2
  calc
    _ = 8*(∫ s in Icc 0 t,curvatureCoefficient G c o hBL hwL u U orbitF hrL s*E s) := integral_const_mul 8 _
    _ ≤ 8*(8*(∫ s in Icc 0 t,P s)*(∫ s in Icc 0 t,s*curvatureCoefficient G c o hBL hwL u U orbitF hrL s)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

variable {a : Domain} (χ : ContDiffBump a)

theorem native_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖GeometricWeightedCurvatureOverlap.rightTensor G c o hBR hwR u V χ 1 t-
        GeometricWeightedCurvatureOverlap.rightTensor G c o hBR hwR u V χ 0 t‖^2≤
      2*(GeometricCurvatureOverlapEnergy.leftPullNorm G c o hwL)^2*
        ‖SmoothBallMultiplier.multiply bL rL χ χ.continuous
          (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)‖^2+
      valueError G c o hBL hBR hwL hwR u U V orbitF hrL t := by
  rw [valueError_at G c o hBL hBR hwL hwR u U V orbitF hrL t]
  exact GeometricWeightedCurvatureOverlap.native_energy_le G c o hBL hBR hwL hwR u U V χ hp hrL hrR t ht

end
end YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlapTime
