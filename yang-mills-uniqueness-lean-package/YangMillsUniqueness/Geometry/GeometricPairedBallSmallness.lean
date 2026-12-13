import YangMillsUniqueness.Geometry.GeometricPhysicalBallPath
import YangMillsUniqueness.Spatial.CommonBallUniformSmallness

/-! Actual curvature paths of two geometric solutions admit one common
small physical ball. Equal initial data give literal equality of their
initial physical connection and curvature classes on that same ball. -/

namespace YangMillsUniqueness.Geometry.GeometricPairedBallSmallness
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)

theorem exists_radius {T : ℝ} {zu zv : Initial G c}
    (u : Model.StruweTemporalSolution (setting G c) zu T)
    (v : Model.StruweTemporalSolution (setting G c) zv T)
    {b : Domain} (hb : b∈(CompactBundleCover.patches i).U)
    {ε δ R : ℝ} (hε : 0<ε) (hδ : 0<δ) (hR : 0<R) :
    ∃ (r : ℝ) (_hr : 0<r) (hBU : ball b r⊆(CompactBundleCover.patches i).U), r<R ∧
      (∀ t : Icc (0 : ℝ) T, ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u t‖<ε) ∧
      ∀ t : Icc (0 : ℝ) T, ‖GeometricPhysicalBallPath.curvaturePath G c i hBU v t‖<δ := by
  have hu := (CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn u.curvature_continuous
  have hv := (CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn v.curvature_continuous
  obtain ⟨r,hr,hBU,hrR,hsmallu,hsmallv⟩ := CommonBallUniformSmallness.exists_ball
    (CompactBundleCover.patches i).open_patch hb
    (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (u.connection t))) hu
    (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (v.connection t))) hv
    hε hδ hR
  exact ⟨r,hr,hBU,hrR,fun t => hsmallu t t.property,fun t => hsmallv t t.property⟩

theorem initial_connection_eq {T : ℝ} {z : Initial G c}
    (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0≤T)
    {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U) :
    GeometricPhysicalBallPath.connectionPath G c i hBU u ⟨0,le_rfl,hT⟩=
      GeometricPhysicalBallPath.connectionPath G c i hBU v ⟨0,le_rfl,hT⟩ :=
  (GeometricPhysicalBallPath.initial_value G c i hBU u hT).trans
    (GeometricPhysicalBallPath.initial_value G c i hBU v hT).symm

theorem initial_curvature_eq {T : ℝ} {z : Initial G c}
    (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0≤T)
    {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U) :
    GeometricPhysicalBallPath.curvaturePath G c i hBU u ⟨0,le_rfl,hT⟩=
      GeometricPhysicalBallPath.curvaturePath G c i hBU v ⟨0,le_rfl,hT⟩ := by
  change GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (u.connection 0))=
    GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (v.connection 0))
  rw [u.initial_value,v.initial_value]

end
end YangMillsUniqueness.Geometry.GeometricPairedBallSmallness
