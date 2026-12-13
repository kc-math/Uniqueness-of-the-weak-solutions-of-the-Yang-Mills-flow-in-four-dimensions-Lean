import YangMillsUniqueness.Geometry.GeometricPhysicalBallInitial
import YangMillsUniqueness.Geometry.GeometricTemporalRealization
import YangMillsUniqueness.Analysis.WeakTimeDerivativeMap
import YangMillsUniqueness.Analysis.ContinuousTimeLpTest

/-! Actual physical-ball paths and temporal data from the constructed
geometric weak solution. The reference term, H1 initial arrays, actual
curvature, L2 velocity and clamped weak derivative are all derived. -/

namespace YangMillsUniqueness.Geometry.GeometricPhysicalBallPath
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment WeakNormalBallTrace WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r ⊆ (CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)

def connectionPath : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :=
  ⟨fun t => GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection t)),
    continuousOn_iff_continuous_domRestrict.mp
      (GeometricPhysicalBallData.continuousOn_connection G c i hBU u.connection_continuous)⟩

def curvaturePath : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r))) :=
  ⟨fun t => GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (u.connection t)),
    continuousOn_iff_continuous_domRestrict.mp
      (GeometricPhysicalBallData.continuousOn_curvature G c i hBU u.curvature_continuous)⟩

def velocity (t : ℝ) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  GeometricPhysicalBallData.coefficient G c i hBU (u.velocity t)

theorem connectionPath_ae (t : Icc (0 : ℝ) T) :
    connectionPath G c i hBU u t =ᵐ[domainMeasure (ball b r)]
      GeometricLocalConnection.connection G c i ((setting G c).coefficient (u.connection t)) :=
  GeometricPhysicalBallData.connection_ae G c i hBU _

theorem curvaturePath_ae (t : Icc (0 : ℝ) T) :
    curvaturePath G c i hBU u t =ᵐ[domainMeasure (ball b r)]
      CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (u.connection t)) :=
  GeometricPhysicalBallData.curvature_ae G c i hBU _

theorem connection_lie (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂domainMeasure (ball b r), ∀ j, connectionPath G c i hBU u t x j ∈ G.lie :=
  GeometricPhysicalBallData.connection_mem_lie G c i hBU _

theorem weak_curvature (t : Icc (0 : ℝ) T) :
    WeakCurvature (ball b r) (connectionPath G c i hBU u t) (curvaturePath G c i hBU u t) :=
  GeometricPhysicalBallData.weak_curvature G c i hBU (u.connection t)

theorem velocity_memLp : MemLp (velocity G c i hBU u) 2 (volume.restrict (Icc 0 T)) :=
  u.velocity_square_integrable.continuousLinearMap_comp (GeometricPhysicalBallData.coefficient G c i hBU)

theorem weakTimeDerivative (hT : 0 ≤ T) :
    Model.HasWeakTimeDerivative
      (fun t => GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection t)))
      (velocity G c i hBU u) T :=
  TemporalDistributionalEquation.add_reference hT
    ((GeometricPhysicalBallData.coefficient G c i hBU).continuous.comp_continuousOn u.connection_continuous)
    (WeakTimeDerivativeMap.map (GeometricPhysicalBallData.coefficient G c i hBU) u.weak_time_derivative)
    (GeometricPhysicalBallData.reference G c i hBU)

theorem clamped_eq (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousTimeLpTest.clamped hT (connectionPath G c i hBU u) t=
      GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection t)) := by
  rw [ContinuousTimeLpTest.clamped,projIcc_of_mem hT ht]
  rfl

theorem clamped_weakTimeDerivative (hT : 0 ≤ T) :
    Model.HasWeakTimeDerivative (ContinuousTimeLpTest.clamped hT (connectionPath G c i hBU u))
      (velocity G c i hBU u) T := by
  intro w η hη
  have he := weakTimeDerivative G c i hBU u hT w η hη
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [clamped_eq G c i hBU u hT ht]

theorem initial_value (hT : 0 ≤ T) :
    connectionPath G c i hBU u ⟨0,le_rfl,hT⟩=WeakConnectionSobolev.valueTwo (GeometricPhysicalBallInitial.values G c i hBU z) := by
  change GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection 0))=_
  rw [u.initial_value,CocycleWeakFlowSetting.initial_coefficient,GeometricPhysicalBallInitial.value_initial]

end
end YangMillsUniqueness.Geometry.GeometricPhysicalBallPath
