import YangMillsUniqueness.Geometry.GeometricTemporalBallFields
import YangMillsUniqueness.Gauge.TensorCurvatureLimit
import YangMillsUniqueness.Analysis.CoulombPathTimeFields

/-! The same actual temporal output has a strongly continuous L2
curvature path. This follows from its proved curvature covariance and
the actual proper gauge and physical curvature paths, without any time
derivative of curvature. Its interval L2 time class is constructed. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalCurvatureContinuity
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricTemporalBallFields
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)

def curvature (t : ℝ) := (nodeAt G c i hBU u O t).connection.curvature

theorem continuous_curvature : Continuous (curvature G c i hBU u O) := by
  have hg : Continuous (fun t : ℝ => (nodeAt G c i hBU u O t).orthogonal) :=
    CoulombPathTimeFields.continuous_orthogonal O.intervalPath
  have hF := (GeometricPhysicalBallPath.curvaturePath G c i hBU u).continuous.comp
    (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))
  have hh := (TensorCurvatureLimit.continuous_conjugate (rank := rank)
    (μ := domainMeasure (ball b r))).comp (hg.prodMk hF)
  exact hh.congr (fun t => (O.curvature (projIcc 0 T hT.le t)).symm)

theorem norm_curvature (t : ℝ) : ‖curvature G c i hBU u O t‖=
    ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u (projIcc 0 T hT.le t)‖ := by
  change ‖(O.node (projIcc 0 T hT.le t)).connection.curvature‖=_
  rw [O.curvature]
  exact TensorCurvatureTransfer.norm_conjugate _ _ _

theorem norm_curvature_le (t : ℝ) : ‖curvature G c i hBU u O t‖≤
    ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u‖ := by
  rw [norm_curvature G c i hBU u O t]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem curvature_memLp : MemLp (curvature G c i hBU u O) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  exact MemLp.of_bound (continuous_curvature G c i hBU u O).stronglyMeasurable.aestronglyMeasurable
    ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u‖ (Eventually.of_forall (norm_curvature_le G c i hBU u O))

def field : Lp (Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r))) 2
    (volume.restrict (Icc (0 : ℝ) T)) :=
  (curvature_memLp G c i hBU u O).toLp (curvature G c i hBU u O)

theorem field_ae : field G c i hBU u O =ᵐ[volume.restrict (Icc (0 : ℝ) T)] curvature G c i hBU u O :=
  MemLp.coeFn_toLp _

theorem norm_sq_integrable : IntegrableOn (fun t => ‖curvature G c i hBU u O t‖^2) (Icc 0 T) :=
  ((continuous_curvature G c i hBU u O).norm.pow 2).integrableOn_Icc

end
end YangMillsUniqueness.Geometry.GeometricTemporalCurvatureContinuity
