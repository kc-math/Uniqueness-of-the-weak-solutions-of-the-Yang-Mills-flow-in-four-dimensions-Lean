import YangMillsUniqueness.Analysis.ConstructedCurvatureTestTimePrimitive
import YangMillsUniqueness.Geometry.GeometricDifferencePrimitive
import YangMillsUniqueness.Geometry.GeometricTemporalCurvatureContinuity

/-! The actual curvature difference has zero initial trace. Every fixed
compact smooth spatial test has the genuine L2 time derivative obtained
from the two actual connection velocities, a literal Bochner primitive
and absolute continuity. These conclusions do not assert spatial H1
curvature regularity or admit curvature itself as a time-dependent test. -/

namespace YangMillsUniqueness.Geometry.GeometricCurvatureTestTimeEvolution
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open GeometricTemporalBallFields
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
local notation "μ" => domainMeasure (ball b r)

def difference (t : ℝ) : Lp (TensorFiber rank) 2 μ :=
  GeometricTemporalCurvatureContinuity.curvature G c i hBU u U t-
    GeometricTemporalCurvatureContinuity.curvature G c i hBU v V t

theorem continuous_difference : Continuous (difference G c i hBU u v U V) :=
  (GeometricTemporalCurvatureContinuity.continuous_curvature G c i hBU u U).sub
    (GeometricTemporalCurvatureContinuity.continuous_curvature G c i hBU v V)

theorem difference_initial (hr : 0<r) : difference G c i hBU u v U V 0=0 := by
  have ha : (nodeAt G c i hBU u U 0).connection.two=(nodeAt G c i hBU v V 0).connection.two :=
    sub_eq_zero.mp (GeometricCriticalComparisonTests.difference_initial G c i hBU u v U V)
  have hu := (nodeAt G c i hBU u U 0).connection.weak_curvature hr
  have hv := (nodeAt G c i hBU v V 0).connection.weak_curvature hr
  rw [←ha] at hv
  exact sub_eq_zero.mpr (WeakExterior.weakCurvature_unique _ _ _ hu hv)

variable (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j k : Fin 4)

def tested (t : ℝ) : MatrixFiber rank :=
  ConstructedCurvatureTestTimePrimitive.tested U φ hφ j k t-
    ConstructedCurvatureTestTimePrimitive.tested V φ hφ j k t

def rate (t : ℝ) : MatrixFiber rank :=
  ConstructedCurvatureTestTimePrimitive.rate U φ hφ j k t-
    ConstructedCurvatureTestTimePrimitive.rate V φ hφ j k t

theorem tested_eq (t : ℝ) : tested G c i hBU u v U V φ hφ j k t=
    CurvatureScalarTestForms.curvatureTest b r φ hφ.continuous j k (difference G c i hBU u v U V t) := by
  rw [difference,map_sub]
  rfl

theorem tested_apply (t : ℝ) : tested G c i hBU u v U V φ hφ j k t=
    ∫ x,φ x • difference G c i hBU u v U V t x j k ∂μ := by
  rw [tested_eq,CurvatureScalarTestForms.curvatureTest_apply]

theorem tested_initial (hr : 0<r) : tested G c i hBU u v U V φ hφ j k 0=0 := by
  rw [tested_eq,difference_initial G c i hBU u v U V hr,map_zero]

theorem continuous_tested : Continuous (tested G c i hBU u v U V φ hφ j k) :=
  ((CurvatureScalarTestForms.curvatureTest b r φ hφ.continuous j k).continuous.comp
    (continuous_difference G c i hBU u v U V)).congr
      (fun t => (tested_eq G c i hBU u v U V φ hφ j k t).symm)

theorem rate_memLp : MemLp (rate G c i hBU u v U V φ hφ j k) 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  (ConstructedCurvatureTestTimePrimitive.rate_memLp U φ hφ j k).sub
    (ConstructedCurvatureTestTimePrimitive.rate_memLp V φ hφ j k)

theorem rate_integrable : IntegrableOn (rate G c i hBU u v U V φ hφ j k) (Icc (0 : ℝ) T) :=
  (ConstructedCurvatureTestTimePrimitive.rate_integrable U φ hφ j k).sub
    (ConstructedCurvatureTestTimePrimitive.rate_integrable V φ hφ j k)

def rateVelocity : Lp (MatrixFiber rank) 2 (volume : Measure ℝ) :=
  RestrictedWeakTimePrimitive.velocity (rate_memLp G c i hBU u v U V φ hφ j k)

theorem rateVelocity_ae : rateVelocity G c i hBU u v U V φ hφ j k
    =ᵐ[volume.restrict (Icc (0 : ℝ) T)] rate G c i hBU u v U V φ hφ j k :=
  RestrictedWeakTimePrimitive.velocity_ae _

theorem primitive (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r)
    {t : ℝ} (ht : t∈Icc 0 T) :
    tested G c i hBU u v U V φ hφ j k t-tested G c i hBU u v U V φ hφ j k 0=
      ∫ τ in Icc 0 t,rate G c i hBU u v U V φ hφ j k τ := by
  have hu := ConstructedCurvatureTestTimePrimitive.primitive U φ hφ j k hr hc hs ht
  have hv := ConstructedCurvatureTestTimePrimitive.primitive V φ hφ j k hr hc hs ht
  have hui := (ConstructedCurvatureTestTimePrimitive.rate_integrable U φ hφ j k).mono_set
    (Icc_subset_Icc le_rfl ht.2)
  have hvi := (ConstructedCurvatureTestTimePrimitive.rate_integrable V φ hφ j k).mono_set
    (Icc_subset_Icc le_rfl ht.2)
  change (_-_)-(_-_)=_
  calc
    _ = (ConstructedCurvatureTestTimePrimitive.tested U φ hφ j k t-
          ConstructedCurvatureTestTimePrimitive.tested U φ hφ j k 0)-
        (ConstructedCurvatureTestTimePrimitive.tested V φ hφ j k t-
          ConstructedCurvatureTestTimePrimitive.tested V φ hφ j k 0) := by abel
    _ = _ := by rw [hu,hv]; exact (integral_sub hui hvi).symm

theorem primitive_zero (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r)
    {t : ℝ} (ht : t∈Icc 0 T) :
    tested G c i hBU u v U V φ hφ j k t=∫ τ in Icc 0 t,rate G c i hBU u v U V φ hφ j k τ := by
  have hp := primitive G c i hBU u v U V φ hφ j k hr hc hs ht
  rwa [tested_initial G c i hBU u v U V φ hφ j k hr,sub_zero] at hp

theorem velocity_primitive (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r)
    {t : ℝ} (ht : t∈Icc 0 T) :
    tested G c i hBU u v U V φ hφ j k t-tested G c i hBU u v U V φ hφ j k 0=
      ∫ τ in 0..t,rateVelocity G c i hBU u v U V φ hφ j k τ := by
  rw [primitive G c i hBU u v U V φ hφ j k hr hc hs ht,
    intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  have he : rateVelocity G c i hBU u v U V φ hφ j k
      =ᵐ[volume.restrict (Icc (0 : ℝ) t)] rate G c i hBU u v U V φ hφ j k :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2)
      (rateVelocity_ae G c i hBU u v U V φ hφ j k)
  exact (integral_congr_ae he).symm

theorem weak_time_derivative (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r) :
    Model.HasWeakTimeDerivative (tested G c i hBU u v U V φ hφ j k)
      (rate G c i hBU u v U V φ hφ j k) T := by
  have hd := PrimitiveWeakDerivative.hasWeakTimeDerivative_of_primitive hT.le
    (rateVelocity G c i hBU u v U V φ hφ j k)
    (fun _ ht => velocity_primitive G c i hBU u v U V φ hφ j k hr hc hs ht)
  intro w η hη
  rw [hd w η hη]
  congr 1
  apply integral_congr_ae
  filter_upwards [rateVelocity_ae G c i hBU u v U V φ hφ j k] with t ht
  rw [ht]

theorem absolutelyContinuous (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (tested G c i hBU u v U V φ hφ j k) 0 T :=
  PrimitiveWeakDerivative.absolutelyContinuousOnInterval_of_primitive (rateVelocity G c i hBU u v U V φ hφ j k)
    (fun _ ht => velocity_primitive G c i hBU u v U V φ hφ j k hr hc hs ht)

end
end YangMillsUniqueness.Geometry.GeometricCurvatureTestTimeEvolution
