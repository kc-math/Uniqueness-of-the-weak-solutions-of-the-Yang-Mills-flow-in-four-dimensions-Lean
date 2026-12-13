import YangMillsUniqueness.Geometry.GeometricOpenRelativeOverlapTime
import YangMillsUniqueness.Geometry.GeometricChartConnectionCurvatureError

/-! BOTH actual whole-overlap connection/curvature errors have derived
unweighted L1 coefficients multiplying the SAME original-ball curvature
comparison energies. The actual mixed endpoint/derivative error is retained. -/
namespace YangMillsUniqueness.Geometry.GeometricOpenConnectionCurvatureErrors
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
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local notation "sL" => GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o
local notation "sR" => GeometricOpenCovariantCurvatureOverlap.rightSmooth G c o
local notation "hpL" => GeometricOpenRelativeOverlapTime.leftPositive G c hBL u orbitF
local notation "hpR" => GeometricOpenRelativeOverlapTime.rightPositive G c hBR u orbitF
local notation "AL" => GeometricOpenRelativeCurvatureOverlap.leftConnection G c o hBL hwL u U
local notation "AR" => GeometricOpenRelativeCurvatureOverlap.rightConnection G c o hBR hwR u V
local notation "FL" => GeometricOpenRelativeCurvatureOverlap.secondLeftCriticalEnergy G c o hBL hwL u U hpL hrL
local notation "FR" => GeometricOpenRelativeCurvatureOverlap.secondRightCriticalEnergy G c o hBR hwR u V hpR hrR
local notation "EL" => GeometricOpenRelativeCurvatureOverlap.leftRelativeEnergy G c o hBL hwL u U hpL hrL
local notation "ER" => GeometricOpenRelativeCurvatureOverlap.rightRelativeEnergy G c o hBR hwR u V hpR hrR

def leftCoefficient (t : ℝ) : ℝ :=
  GeometricChartConnectionCurvatureError.coefficient (U 1) (hpL 1) hrL wL sL hwL t

def rightCoefficient (t : ℝ) : ℝ :=
  GeometricChartConnectionCurvatureError.coefficient (V 1) (hpR 1) hrR wR sR hwR t

def leftError (t : ℝ) : ℝ :=
  GeometricChartConnectionCurvatureError.error (U 0) (U 1) (hpL 1) hrL wL sL hwL t

def rightError (t : ℝ) : ℝ :=
  GeometricChartConnectionCurvatureError.error (V 0) (V 1) (hpR 1) hrR wR sR hwR t

def leftNativeEnergy (t : ℝ) : ℝ :=
  ‖ConstructedGeneratorDifferenceFields.curvatureDifference (U 0) (U 1) t‖^2

def rightNativeEnergy (t : ℝ) : ℝ :=
  ‖ConstructedGeneratorDifferenceFields.curvatureDifference (V 0) (V 1) t‖^2

theorem leftError_at (t : Icc (0 : ℝ) T) :
    leftError G c o hBL hwL u U orbitF hrL t=16*‖AL 0 t-AL 1 t‖^2*FL t := by
  simp only [leftError,GeometricChartConnectionCurvatureError.error,
    GeometricChartConnectionCurvatureError.connectionDifference,ConstructedCurvatureChartCovariant.connectionFour,
    GeometricCurvatureCriticalTime.energy,GeometricOpenRelativeCurvatureOverlap.leftConnection,
    GeometricOpenSpatialOverlapGauge.leftConnectionFour,GeometricOpenRelativeCurvatureOverlap.secondLeftCriticalEnergy,
    GeometricOpenRelativeCurvatureOverlap.leftCritical,GeometricOpenRelativeCurvatureOverlap.leftGraph,
    GeometricOpenCovariantCurvatureOverlap.leftGraph,projIcc_of_mem hT.le t.property]
  rfl

theorem rightError_at (t : Icc (0 : ℝ) T) :
    rightError G c o hBR hwR u V orbitF hrR t=16*‖AR 0 t-AR 1 t‖^2*FR t := by
  simp only [rightError,GeometricChartConnectionCurvatureError.error,
    GeometricChartConnectionCurvatureError.connectionDifference,ConstructedCurvatureChartCovariant.connectionFour,
    GeometricCurvatureCriticalTime.energy,GeometricOpenRelativeCurvatureOverlap.rightConnection,
    GeometricOpenSpatialOverlapGauge.rightConnectionFour,GeometricOpenRelativeCurvatureOverlap.secondRightCriticalEnergy,
    GeometricOpenRelativeCurvatureOverlap.rightCritical,GeometricOpenRelativeCurvatureOverlap.rightGraph,
    GeometricOpenCovariantCurvatureOverlap.rightGraph,projIcc_of_mem hT.le t.property]
  rfl

theorem leftError_le (t : ℝ) : leftError G c o hBL hwL u U orbitF hrL t≤
    leftCoefficient G c o hBL hwL u U orbitF hrL t*leftNativeEnergy G c hBL u U t :=
  GeometricChartConnectionCurvatureError.error_le_native (U 0) (U 1) (hpL 1) hrL wL sL hwL
    (UniformSmoothCoulombBall.absorption rank) t

theorem rightError_le (t : ℝ) : rightError G c o hBR hwR u V orbitF hrR t≤
    rightCoefficient G c o hBR hwR u V orbitF hrR t*rightNativeEnergy G c hBR u V t :=
  GeometricChartConnectionCurvatureError.error_le_native (V 0) (V 1) (hpR 1) hrR wR sR hwR
    (UniformSmoothCoulombBall.absorption rank) t

theorem leftCoefficient_integrable : IntegrableOn (leftCoefficient G c o hBL hwL u U orbitF hrL) (Icc 0 T) volume :=
  GeometricChartConnectionCurvatureError.coefficient_integrable G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
    i hBL (U 1) (hpL 1) hrL wL sL hwL

theorem rightCoefficient_integrable : IntegrableOn (rightCoefficient G c o hBR hwR u V orbitF hrR) (Icc 0 T) volume :=
  GeometricChartConnectionCurvatureError.coefficient_integrable G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
    j hBR (V 1) (hpR 1) hrR wR sR hwR

theorem leftCoefficient_nonneg (t : ℝ) : 0≤leftCoefficient G c o hBL hwL u U orbitF hrL t :=
  GeometricChartConnectionCurvatureError.coefficient_nonneg (U 1) (hpL 1) hrL wL sL hwL t

theorem rightCoefficient_nonneg (t : ℝ) : 0≤rightCoefficient G c o hBR hwR u V orbitF hrR t :=
  GeometricChartConnectionCurvatureError.coefficient_nonneg (V 1) (hpR 1) hrR wR sR hwR t

theorem leftNativeProduct_integrable : IntegrableOn
    (fun t => leftCoefficient G c o hBL hwL u U orbitF hrL t*leftNativeEnergy G c hBL u U t) (Icc 0 T) volume :=
  GeometricChartConnectionCurvatureError.native_error_integrable G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
    i hBL (U 0) (U 1) (hpL 1) hrL wL sL hwL

theorem rightNativeProduct_integrable : IntegrableOn
    (fun t => rightCoefficient G c o hBR hwR u V orbitF hrR t*rightNativeEnergy G c hBR u V t) (Icc 0 T) volume :=
  GeometricChartConnectionCurvatureError.native_error_integrable G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
    j hBR (V 0) (V 1) (hpR 1) hrR wR sR hwR

theorem leftError_integrable : IntegrableOn (leftError G c o hBL hwL u U orbitF hrL) (Icc 0 T) volume :=
  GeometricChartConnectionCurvatureError.error_integrable G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
    i hBL (U 0) (U 1) (hpL 1) hrL wL sL hwL

theorem rightError_integrable : IntegrableOn (rightError G c o hBR hwR u V orbitF hrR) (Icc 0 T) volume :=
  GeometricChartConnectionCurvatureError.error_integrable G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
    j hBR (V 0) (V 1) (hpR 1) hrR wR sR hwR

theorem total_relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ER t≤4*EL t+GeometricOpenRelativeOverlapTime.overlapError G c o hBL hBR hwL hwR u U V orbitF hrL t+
      leftCoefficient G c o hBL hwL u U orbitF hrL t*leftNativeEnergy G c hBL u U t+
      rightCoefficient G c o hBR hwR u V orbitF hrR t*rightNativeEnergy G c hBR u V t := by
  have he := GeometricOpenRelativeOverlapTime.total_relative_energy_le G c o hBL hBR hwL hwR u U V orbitF hrL hrR t ht
  rw [←leftError_at G c o hBL hwL u U orbitF hrL t,←rightError_at G c o hBR hwR u V orbitF hrR t] at he
  exact he.trans (add_le_add (add_le_add_right (leftError_le G c o hBL hwL u U orbitF hrL t) _)
    (rightError_le G c o hBR hwR u V orbitF hrR t))


def totalError (t : ℝ) : ℝ :=
  GeometricOpenRelativeOverlapTime.overlapError G c o hBL hBR hwL hwR u U V orbitF hrL t+
    leftError G c o hBL hwL u U orbitF hrL t+rightError G c o hBR hwR u V orbitF hrR t

include hJoint in
theorem totalError_integrable {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (totalError G c o hBL hBR hwL hwR u U V orbitF hrL hrR) (Icc 0 t) volume := by
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := fun _ hs => ⟨hs.1,hs.2.trans (ht.2.trans hτT.le)⟩
  exact ((GeometricOpenRelativeOverlapTime.overlapError_integrable G c o hBL hBR hwL hwR u U V orbitF
      hJoint hrL hτ0 hτT ht).add
    ((leftError_integrable G c o hBL hwL u U orbitF hrL).mono_set hsub)).add
    ((rightError_integrable G c o hBR hwR u V orbitF hrR).mono_set hsub)

theorem total_relative_energy_le_totalError (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ER t≤4*EL t+totalError G c o hBL hBR hwL hwR u U V orbitF hrL hrR t := by
  have he := GeometricOpenRelativeOverlapTime.total_relative_energy_le G c o hBL hBR hwL hwR u U V orbitF hrL hrR t ht
  rw [←leftError_at G c o hBL hwL u U orbitF hrL t,←rightError_at G c o hBR hwR u V orbitF hrR t] at he
  simpa only [totalError,add_assoc] using he

include hJoint in
theorem totalError_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,totalError G c o hBL hBR hwL hwR u U V orbitF hrL hrR s)≤
      128*(∫ s in Icc 0 t,GeometricOpenOverlapTime.source G c o hBL hBR u U V s)*
        (∫ s in Icc 0 t,s*GeometricOpenOverlapTime.coefficient G c o hBL hwL u U orbitF hrL s)+
      (∫ s in Icc 0 t,leftCoefficient G c o hBL hwL u U orbitF hrL s*leftNativeEnergy G c hBL u U s)+
      (∫ s in Icc 0 t,rightCoefficient G c o hBR hwR u V orbitF hrR s*rightNativeEnergy G c hBR u V s) := by
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := fun _ hs => ⟨hs.1,hs.2.trans (ht.2.trans hτT.le)⟩
  have hO := GeometricOpenRelativeOverlapTime.overlapError_integrable G c o hBL hBR hwL hwR u U V orbitF hJoint hrL hτ0 hτT ht
  have hL := (leftError_integrable G c o hBL hwL u U orbitF hrL).mono_set hsub
  have hR := (rightError_integrable G c o hBR hwR u V orbitF hrR).mono_set hsub
  change (∫ s in Icc 0 t,GeometricOpenRelativeOverlapTime.overlapError G c o hBL hBR hwL hwR u U V orbitF hrL s+
    leftError G c o hBL hwL u U orbitF hrL s+rightError G c o hBR hwR u V orbitF hrR s)≤_
  have heq := integral_add (hO.add hL) hR
  have heq2 := integral_add hO hL
  simp only [Pi.add_apply] at heq heq2
  rw [heq,heq2]
  exact add_le_add
    (add_le_add (GeometricOpenRelativeOverlapTime.overlapError_integral_le G c o hBL hBR hwL hwR u U V orbitF hJoint hrL hτ0 hτT ht)
      (GeometricChartConnectionCurvatureError.error_integral_le G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
        i hBL (U 0) (U 1) (hpL 1) hrL wL sL hwL (ht.2.trans hτT.le)))
    (GeometricChartConnectionCurvatureError.error_integral_le G c (u 0) (u 1) hT (orbitF 0) (orbitF 1)
      j hBR (V 0) (V 1) (hpR 1) hrR wR sR hwR (ht.2.trans hτT.le))

end
end YangMillsUniqueness.Geometry.GeometricOpenConnectionCurvatureErrors
