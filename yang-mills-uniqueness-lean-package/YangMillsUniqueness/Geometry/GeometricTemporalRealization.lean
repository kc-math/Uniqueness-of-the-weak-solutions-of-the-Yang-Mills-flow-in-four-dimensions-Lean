import YangMillsUniqueness.Geometry.CocycleCurvatureGraphLift
import YangMillsUniqueness.Geometry.GeometricFlowEquation
import Mathlib.Topology.Order.ProjIcc

/-! Construct an actual temporal weak solution from intrinsic physical
coefficient/curvature curves, literal local weak curvature, the geometric
weak time derivative and the metric-volume distributional PDE. No admitted
connection curve or variational-integrability premise is supplied. The
positive-time smooth orbit and dissipation of the restricted Struwe source
are additional, still separate, obligations. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def curve {T : ℝ} (hT : 0 ≤ T) (a : ℝ → Coefficient G c) (F : ℝ → Curvature G c)
    (hF : ∀ t ∈ Icc 0 T, CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t)) :
    ℝ → Connection G c := fun t =>
  CocycleCurvatureGraphLift.lift G c (a (projIcc 0 T hT t)) (F (projIcc 0 T hT t))
    (hF _ (projIcc 0 T hT t).property)

theorem coefficient_curve {T : ℝ} (hT : 0 ≤ T) (a : ℝ → Coefficient G c) (F : ℝ → Curvature G c)
    (hF : ∀ t ∈ Icc 0 T, CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (t : ℝ) (ht : t ∈ Icc 0 T) : (setting G c).coefficient (curve G c hT a F hF t)=a t := by
  simp only [curve,CocycleCurvatureGraphLift.coefficient_lift,projIcc_of_mem hT ht]

theorem curvature_curve {T : ℝ} (hT : 0 ≤ T) (a : ℝ → Coefficient G c) (F : ℝ → Curvature G c)
    (hF : ∀ t ∈ Icc 0 T, CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (t : ℝ) (ht : t ∈ Icc 0 T) : (setting G c).curvature (curve G c hT a F hF t)=F t := by
  simp only [curve,CocycleCurvatureGraphLift.curvature_lift,projIcc_of_mem hT ht]

theorem coefficient_continuous {T : ℝ} (hT : 0 ≤ T) (a : ℝ → Coefficient G c)
    (F : ℝ → Curvature G c)
    (hF : ∀ t ∈ Icc 0 T, CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun t => (setting G c).coefficient (curve G c hT a F hF t)) (Icc 0 T) :=
  ha.congr (fun t ht => coefficient_curve G c hT a F hF t ht)

theorem curvature_continuous {T : ℝ} (hT : 0 ≤ T) (a : ℝ → Coefficient G c)
    (F : ℝ → Curvature G c)
    (hF : ∀ t ∈ Icc 0 T, CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (hFc : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t => (setting G c).curvature (curve G c hT a F hF t)) (Icc 0 T) :=
  hFc.congr (fun t ht => curvature_curve G c hT a F hF t ht)

theorem weak_time_curve {T : ℝ} (hT : 0 ≤ T) (a v : ℝ → Coefficient G c)
    (F : ℝ → Curvature G c)
    (hF : ∀ t ∈ Icc 0 T, CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (hw : HasGeometricTimeDerivative G c a v T) :
    Model.HasWeakTimeDerivative (fun t => (setting G c).coefficient (curve G c hT a F hF t)) v T := by
  intro w η hη
  calc
    _ = ∫ t in Icc 0 T, inner ℝ (a t) w * deriv η t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [coefficient_curve G c hT a F hF t ht]
    _ = _ := (geometric_time_derivative_iff G c a v T).mp hw w η hη

def temporalSolution {T : ℝ} (hT : 0<T) (z : Initial G c)
    (a v : ℝ → Coefficient G c) (F : ℝ → Curvature G c)
    (hF : ∀ t ∈ Icc 0 T, CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (ha : ContinuousOn a (Icc 0 T)) (hFc : ContinuousOn F (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : HasGeometricTimeDerivative G c a v T)
    (h0 : a 0=CocycleIntrinsicL2Space.h1Coefficient G c z)
    (hPDE : DistributionalFlow G c a F T) : Model.StruweTemporalSolution (setting G c) z T where
  connection := curve G c hT.le a F hF
  velocity := v
  connection_continuous := coefficient_continuous G c hT.le a F hF ha
  velocity_square_integrable := hv
  weak_time_derivative := weak_time_curve G c hT.le a v F hF hw
  initial_value := by
    apply (setting G c).coefficient_injective
    rw [coefficient_curve G c hT.le a F hF 0 ⟨le_rfl,hT.le⟩,initial_coefficient,h0]
  curvature_continuous := curvature_continuous G c hT.le a F hF hFc
  variational_integrable := CovariantTestContinuity.variational_integrable G c
    (coefficient_continuous G c hT.le a F hF ha) (curvature_continuous G c hT.le a F hF hFc)
  variational_identity := by
    intro ψ η hη
    have hvel := (distributional_iff_velocity G c ha hv hw hFc).mp hPDE ψ η hη
    calc
      _ = ∫ t in Icc 0 T, (testPair G c (v t) ψ+curvaturePair G c (a t) (F t) ψ)*η t := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        dsimp only
        rw [testPair_eq_inner,curvaturePair_eq_inner,
          CovariantTestContinuity.covariant_from_coefficient,
          coefficient_curve G c hT.le a F hF t ht,curvature_curve G c hT.le a F hF t ht]
        rfl
      _ = 0 := hvel

theorem exists_temporal_solution {T : ℝ} (hT : 0<T) (z : Initial G c)
    (a v : ℝ → Coefficient G c) (F : ℝ → Curvature G c)
    (hF : ∀ t ∈ Icc 0 T, CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (ha : ContinuousOn a (Icc 0 T)) (hFc : ContinuousOn F (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : HasGeometricTimeDerivative G c a v T)
    (h0 : a 0=CocycleIntrinsicL2Space.h1Coefficient G c z)
    (hPDE : DistributionalFlow G c a F T) :
    ∃ A : Model.StruweTemporalSolution (setting G c) z T, A.velocity=v ∧
      ∀ t ∈ Icc 0 T, (setting G c).coefficient (A.connection t)=a t ∧
        (setting G c).curvature (A.connection t)=F t := by
  refine ⟨temporalSolution G c hT z a v F hF ha hFc hv hw h0 hPDE,rfl,?_⟩
  intro t ht
  exact ⟨coefficient_curve G c hT.le a F hF t ht,curvature_curve G c hT.le a F hF t ht⟩

theorem solution_geometric_time_derivative {T : ℝ} {z : Initial G c}
    (A : Model.StruweTemporalSolution (setting G c) z T) :
    HasGeometricTimeDerivative G c (fun t => (setting G c).coefficient (A.connection t)) A.velocity T :=
  (geometric_time_derivative_iff G c _ _ T).mpr A.weak_time_derivative

theorem solution_distributional_flow {T : ℝ} {z : Initial G c}
    (A : Model.StruweTemporalSolution (setting G c) z T) :
    DistributionalFlow G c (fun t => (setting G c).coefficient (A.connection t))
      (fun t => (setting G c).curvature (A.connection t)) T := by
  apply (distributional_iff_velocity G c A.connection_continuous A.velocity_square_integrable
    (solution_geometric_time_derivative G c A) A.curvature_continuous).mpr
  intro ψ η hη
  have h := A.variational_identity ψ η hη
  have htest : (setting G c).testEmbedding ψ = testEmbedding G c ψ := rfl
  simpa only [testPair_eq_inner,curvaturePair_eq_inner,htest,
    ← CovariantTestContinuity.covariant_from_coefficient G c] using h

end
end YangMillsUniqueness.Geometry.GeometricTemporalRealization
