import YangMillsUniqueness.Geometry.GeometricOpenRelativeCurvatureOverlap
import YangMillsUniqueness.Geometry.GeometricOpenOverlapTime

/-! The exact SAME derivative coefficient and endpoint in the whole-open
TWO-flow relative estimate have their derived mixed-error time integral.
Both connection-difference times curvature errors remain explicit. -/
namespace YangMillsUniqueness.Geometry.GeometricOpenRelativeOverlapTime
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
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hwL : o.leftWindow.image⊆ball bL rL) (hwR : o.rightWindow.image⊆ball bR rR)
  {T : ℝ} {z : Initial G c} (u : Fin 2 → Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : ∀ k,GeometricBallTemporalCoulomb.Output G c i hBL (u k) hT PL)
  (V : ∀ k,GeometricBallTemporalCoulomb.Output G c j hBR (u k) hT PR)
  (orbitF : ∀ k : Fin 2,∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c (u k) i)
  (hJoint : UniformParentJointSourceRealization.Joint G c (u 0) (u 1) (orbitF 0) (orbitF 1))
  (hrL : 0<rL) (hrR : 0<rR)
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "sL" => GeometricCurvatureOverlapEnergy.leftSmooth G c o
local notation "Λ" => GeometricOpenOverlapTime.coefficient G c o hBL hwL u U orbitF hrL
local notation "E" => GeometricOpenOverlapTime.endpointEnergy G c o hBL hBR hwL hwR u U V
local notation "P" => GeometricOpenOverlapTime.source G c o hBL hBR u U V

set_option linter.defProp false in
def leftPositive (k : Fin 2) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL (u k) t) := by
  fin_cases k
  · exact GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c (u 0) (u 1) (orbitF 0) (orbitF 1) false i hBL t ht
  · exact GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c (u 0) (u 1) (orbitF 0) (orbitF 1) true i hBL t ht

set_option linter.defProp false in
def rightPositive (k : Fin 2) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
      (GeometricPhysicalBallPath.connectionPath G c j hBR (u k) t) := by
  fin_cases k
  · exact GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c (u 0) (u 1) (orbitF 0) (orbitF 1) false j hBR t ht
  · exact GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c (u 0) (u 1) (orbitF 0) (orbitF 1) true j hBR t ht
local notation "hpL" => leftPositive G c hBL u orbitF
local notation "hpR" => rightPositive G c hBR u orbitF
local notation "H" => GeometricOpenRelativeCurvatureOverlap.endpoint G c o hBL hBR hwL hwR u U V
local notation "EL" => GeometricOpenRelativeCurvatureOverlap.leftRelativeEnergy G c o hBL hwL u U hpL hrL
local notation "ER" => GeometricOpenRelativeCurvatureOverlap.rightRelativeEnergy G c o hBR hwR u V hpR hrR
local notation "AL" => GeometricOpenRelativeCurvatureOverlap.leftConnection G c o hBL hwL u U
local notation "AR" => GeometricOpenRelativeCurvatureOverlap.rightConnection G c o hBR hwR u V
local notation "FL" => GeometricOpenRelativeCurvatureOverlap.secondLeftCriticalEnergy G c o hBL hwL u U hpL hrL
local notation "FR" => GeometricOpenRelativeCurvatureOverlap.secondRightCriticalEnergy G c o hBR hwR u V hpR hrR

theorem coefficient_at (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Λ t=GeometricOpenRelativeCurvatureOverlap.secondDerivativeCriticalEnergy G c o hBL hwL u U hpL hrL t ht := by
  have he (a b k : Fin 4) :
      ConstructedHigherCurvatureChartTime.critical (U 1) (GeometricOpenOverlapTime.positive G c hBL u orbitF)
        hrL wL sL hwL a b k t=
      GeometricOpenRelativeCurvatureOverlap.secondDerivativeCritical G c o hBL hwL u U hpL hrL t ht a b k :=
    ConstructedHigherCurvatureChartTime.critical_at (U 1) (GeometricOpenOverlapTime.positive G c hBL u orbitF)
      hrL wL sL hwL (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) a b k
  unfold GeometricOpenOverlapTime.coefficient ConstructedHigherCurvatureChartTime.energy
    GeometricOpenRelativeCurvatureOverlap.secondDerivativeCriticalEnergy
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun k _ => congrArg (fun C => ‖C‖^2) (he a b k))))

theorem endpointEnergy_at (t : Icc (0 : ℝ) T) : E t=‖H t‖^2 := by
  simp only [GeometricOpenOverlapTime.endpointEnergy,ConstructedChartOverlapEndpointTime.energy,
    ConstructedChartOverlapEndpointTime.family,GeometricOpenRelativeCurvatureOverlap.endpoint,
    GeometricCurvatureOverlapEnergy.endpoint,projIcc_of_mem hT.le t.property]

def overlapError (t : ℝ) : ℝ := 16*(Λ t*E t)

theorem overlapError_at (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    overlapError G c o hBL hBR hwL hwR u U V orbitF hrL t=
      16*‖H t‖^2*GeometricOpenRelativeCurvatureOverlap.secondDerivativeCriticalEnergy G c o hBL hwL u U hpL hrL t ht := by
  unfold overlapError
  rw [coefficient_at G c o hBL hwL u U orbitF hrL t ht,endpointEnergy_at G c o hBL hBR hwL hwR u U V t]
  ring

theorem overlapError_nonneg (t : ℝ) : 0≤overlapError G c o hBL hBR hwL hwR u U V orbitF hrL t := by
  have hc := GeometricOpenOverlapTime.coefficient_nonneg G c o hBL hwL u U orbitF hrL t
  unfold overlapError GeometricOpenOverlapTime.endpointEnergy ConstructedChartOverlapEndpointTime.energy
  exact mul_nonneg (by norm_num) (mul_nonneg hc (sq_nonneg _))

theorem total_relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ER t≤4*EL t+overlapError G c o hBL hBR hwL hwR u U V orbitF hrL t+
      16*‖AL 0 t-AL 1 t‖^2*FL t+16*‖AR 0 t-AR 1 t‖^2*FR t := by
  rw [overlapError_at G c o hBL hBR hwL hwR u U V orbitF hrL t ht]
  exact GeometricOpenRelativeCurvatureOverlap.total_relative_energy_le G c o hBL hBR hwL hwR u U V hpL hpR hrL hrR t ht

include hJoint in
theorem overlapError_integrable {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (overlapError G c o hBL hBR hwL hwR u U V orbitF hrL) (Icc 0 t) volume :=
  (GeometricOpenOverlapTime.weighted_endpoint_integral_le G c o hBL hBR hwL hwR u U V orbitF hJoint hrL hτ0 hτT ht).1.const_mul 16

include hJoint in
theorem overlapError_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,overlapError G c o hBL hBR hwL hwR u U V orbitF hrL s)≤
      128*(∫ s in Icc 0 t,P s)*(∫ s in Icc 0 t,s*Λ s) := by
  have hb := (GeometricOpenOverlapTime.weighted_endpoint_integral_le G c o hBL hBR hwL hwR u U V orbitF hJoint hrL hτ0 hτT ht).2
  calc
    _ = 16*(∫ s in Icc 0 t,Λ s*E s) := integral_const_mul 16 _
    _ ≤ 16*(8*(∫ s in Icc 0 t,P s)*(∫ s in Icc 0 t,s*Λ s)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end
end YangMillsUniqueness.Geometry.GeometricOpenRelativeOverlapTime
