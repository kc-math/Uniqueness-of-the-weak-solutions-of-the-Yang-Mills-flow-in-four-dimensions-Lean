import YangMillsUniqueness.Geometry.GeometricCriticalComparisonTests

/-! The actual difference of the two temporal gauge outputs has the
genuine global L2 difference velocity and its literal Bochner primitive,
weak time derivative and absolute continuity. The initial value is zero
by the already-proved common actual initial gauge identification. -/

namespace YangMillsUniqueness.Geometry.GeometricDifferencePrimitive
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open GeometricTemporalBallFields GeometricCriticalComparisonTests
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)

def velocity : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ) :=
  U.temporal.velocity-V.temporal.velocity

theorem velocity_ae : ∀ᵐ t ∂volume, velocity G c i hBU u v U V t=U.temporal.velocity t-V.temporal.velocity t := by
  have h := Lp.coeFn_sub U.temporal.velocity V.temporal.velocity
  filter_upwards [h] with t ht
  exact ht

theorem velocity_integrable : IntegrableOn (velocity G c i hBU u v U V) (Icc 0 T) :=
  integrableOn_Lp_of_measure_ne_top _ (by norm_num) measure_Icc_lt_top.ne

theorem primitive {t : ℝ} (ht : t∈Icc 0 T) :
    difference G c i hBU u v U V t-difference G c i hBU u v U V 0=
      ∫ s in 0..t,velocity G c i hBU u v U V s := by
  have hz : (0 : ℝ)∈Icc 0 T := ⟨le_rfl,hT.le⟩
  have hu : (nodeAt G c i hBU u U t).connection.two-(nodeAt G c i hBU u U 0).connection.two=
      ∫ s in 0..t,U.temporal.velocity s := by
    change (U.node (projIcc 0 T hT.le t)).connection.two-(U.node (projIcc 0 T hT.le 0)).connection.two=_
    rw [projIcc_of_mem hT.le ht,projIcc_of_mem hT.le hz]
    exact U.connection_primitive ⟨t,ht⟩
  have hv : (nodeAt G c i hBU v V t).connection.two-(nodeAt G c i hBU v V 0).connection.two=
      ∫ s in 0..t,V.temporal.velocity s := by
    change (V.node (projIcc 0 T hT.le t)).connection.two-(V.node (projIcc 0 T hT.le 0)).connection.two=_
    rw [projIcc_of_mem hT.le ht,projIcc_of_mem hT.le hz]
    exact V.connection_primitive ⟨t,ht⟩
  have hUi : IntegrableOn U.temporal.velocity (Icc 0 T) := integrableOn_Lp_of_measure_ne_top _ (by norm_num) measure_Icc_lt_top.ne
  have hVi : IntegrableOn V.temporal.velocity (Icc 0 T) := integrableOn_Lp_of_measure_ne_top _ (by norm_num) measure_Icc_lt_top.ne
  have hUint : IntervalIntegrable U.temporal.velocity volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hUi.mono_set (Icc_subset_Icc le_rfl ht.2))
  have hVint : IntervalIntegrable V.temporal.velocity volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hVi.mono_set (Icc_subset_Icc le_rfl ht.2))
  have he : (∫ s in 0..t,velocity G c i hBU u v U V s)=
      (∫ s in 0..t,U.temporal.velocity s)-(∫ s in 0..t,V.temporal.velocity s) := by
    rw [←intervalIntegral.integral_sub hUint hVint]
    apply intervalIntegral.integral_congr_ae
    exact (velocity_ae G c i hBU u v U V).mono (fun _ he _ => he)
  rw [he,←hu,←hv]
  dsimp only [difference]
  abel

theorem primitive_zero {t : ℝ} (ht : t∈Icc 0 T) :
    difference G c i hBU u v U V t=∫ s in 0..t,velocity G c i hBU u v U V s := by
  have hp := primitive G c i hBU u v U V ht
  rwa [difference_initial G c i hBU u v U V,sub_zero] at hp

theorem weak_time_derivative : Model.HasWeakTimeDerivative (difference G c i hBU u v U V)
    (velocity G c i hBU u v U V) T :=
  PrimitiveWeakDerivative.hasWeakTimeDerivative_of_primitive hT.le (velocity G c i hBU u v U V)
    (fun _ ht => primitive G c i hBU u v U V ht)

theorem absolutelyContinuous : PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
    (difference G c i hBU u v U V) 0 T :=
  PrimitiveWeakDerivative.absolutelyContinuousOnInterval_of_primitive (velocity G c i hBU u v U V)
    (fun _ ht => primitive G c i hBU u v U V ht)

end
end YangMillsUniqueness.Geometry.GeometricDifferencePrimitive
