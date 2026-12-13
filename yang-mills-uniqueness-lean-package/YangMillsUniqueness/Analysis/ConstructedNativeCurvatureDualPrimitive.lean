import YangMillsUniqueness.Analysis.ConstructedNativeCurvatureDualTime
import YangMillsUniqueness.Spatial.NativeCurvatureScalarDual
import YangMillsUniqueness.Spatial.SupportedScalarTestTotality

/-! The SAME actual curvature has its literal Bochner primitive in the
dual of the supported global H1 test space. The proved scalar test
identity and genuine totality extend it to every supported H1 test.
The actual rate is the previously constructed covariant exterior rate.
This is not a curvature energy chain rule. -/

namespace YangMillsUniqueness.ConstructedNativeCurvatureDualPrimitive
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature NativeCurvatureDualPairing
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def curvature (i j : Fin 4) (t : ℝ) : StrongDual ℝ (Test rank b r) :=
  valueL (rank := rank) b r i j (ConstructedCurvatureTestTimePrimitive.curvature O t)

theorem curvature_scalar (i j : Fin 4) (t : ℝ) (τ : GlobalSobolevGraph.Test) (M : MatrixFiber rank)
    (hs : tsupport τ.fn⊆ball b r) : curvature O i j t (SupportedScalarTestGraph.test τ M b r hs)=
      inner ℝ (ConstructedCurvatureTestTimePrimitive.tested O τ.fn τ.smooth i j t) M :=
  NativeCurvatureScalarDual.value_scalar b r τ M hs i j _

theorem rate_scalar (i j : Fin 4) (t : ℝ) (τ : GlobalSobolevGraph.Test) (M : MatrixFiber rank)
    (hs : tsupport τ.fn⊆ball b r) :
    ConstructedNativeCurvatureDualTime.rate O i j t (SupportedScalarTestGraph.test τ M b r hs)=
      inner ℝ (ConstructedCurvatureTestTimePrimitive.rate O τ.fn τ.smooth i j t) M := by
  rw [ConstructedNativeCurvatureDualTime.rate,NativeCurvatureScalarDual.rate_scalar b r τ M hs
    (ConstructedNativeCurvatureDualTime.connection O t) (ConstructedCurvatureTestTimePrimitive.connection O t)
    (O.temporal.velocity t) (ConstructedNativeCurvatureDualTime.connection_ae_two O t)
    (ConstructedNativeCurvatureDualTime.connection_skew O t) i j]
  congr 1
  exact (ConstructedCurvatureTestTimePrimitive.rate_apply O τ.fn τ.smooth i j t).symm

theorem rate_integrable (i j : Fin 4) : IntegrableOn (ConstructedNativeCurvatureDualTime.rate O i j) (Icc 0 T) :=
  (ConstructedNativeCurvatureDualTime.rate_memLp O i j).integrable (by norm_num)

theorem primitive (hr : 0<r) (i j : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    curvature O i j t-curvature O i j 0=∫ τ in Icc 0 t,ConstructedNativeCurvatureDualTime.rate O i j τ := by
  apply SupportedScalarTestTotality.eq_of_scalar (rank := rank) b r _ _ _ hr
  intro σ M hs
  let z := SupportedScalarTestGraph.test σ M b r hs
  have hp := ConstructedCurvatureTestTimePrimitive.primitive O σ.fn σ.smooth i j hr σ.compact hs ht
  have hi := (ConstructedCurvatureTestTimePrimitive.rate_integrable O σ.fn σ.smooth i j).mono_set
    (Icc_subset_Icc le_rfl ht.2)
  have hR := (rate_integrable O i j).mono_set (Icc_subset_Icc le_rfl ht.2)
  calc
    _ = inner ℝ (ConstructedCurvatureTestTimePrimitive.tested O σ.fn σ.smooth i j t-
        ConstructedCurvatureTestTimePrimitive.tested O σ.fn σ.smooth i j 0) M := by
      rw [sub_apply,curvature_scalar,curvature_scalar,inner_sub_left]
    _ = inner ℝ (∫ τ in Icc 0 t,ConstructedCurvatureTestTimePrimitive.rate O σ.fn σ.smooth i j τ) M := congrArg (fun x : MatrixFiber rank => inner ℝ x M) hp
    _ = ∫ τ in Icc 0 t,inner ℝ (ConstructedCurvatureTestTimePrimitive.rate O σ.fn σ.smooth i j τ) M :=
      by simpa only [real_inner_comm,innerSL_apply_apply] using ((innerSL ℝ M).integral_comp_comm hi).symm
    _ = ∫ τ in Icc 0 t,ConstructedNativeCurvatureDualTime.rate O i j τ z := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun τ => (rate_scalar O i j τ σ M hs).symm)
    _ = (∫ τ in Icc 0 t,ConstructedNativeCurvatureDualTime.rate O i j τ) z :=
      (ContinuousLinearMap.integral_apply hR z).symm

def evalVelocity (i j : Fin 4) (z : Test rank b r) : Lp ℝ 2 (volume : Measure ℝ) :=
  RestrictedWeakTimePrimitive.velocity
    ((ConstructedNativeCurvatureDualTime.rate_memLp O i j).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ z))

theorem evalVelocity_ae (i j : Fin 4) (z : Test rank b r) : evalVelocity O i j z =ᵐ[ν]
    fun t => ConstructedNativeCurvatureDualTime.rate O i j t z := RestrictedWeakTimePrimitive.velocity_ae _

theorem eval_primitive (hr : 0<r) (i j : Fin 4) (z : Test rank b r) {t : ℝ} (ht : t∈Icc 0 T) :
    curvature O i j t z-curvature O i j 0 z=∫ τ in 0..t,evalVelocity O i j z τ := by
  have hp := congrArg (fun L : StrongDual ℝ (Test rank b r) => L z) (primitive O hr i j ht)
  change (curvature O i j t z-curvature O i j 0 z)=_ at hp
  rw [hp,intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  have hR := (rate_integrable O i j).mono_set (Icc_subset_Icc le_rfl ht.2)
  change (∫ τ in Icc 0 t,ConstructedNativeCurvatureDualTime.rate O i j τ) z=
    ∫ τ in Icc 0 t,evalVelocity O i j z τ
  rw [ContinuousLinearMap.integral_apply hR z]
  have he : evalVelocity O i j z =ᵐ[volume.restrict (Icc (0 : ℝ) t)]
      fun τ => ConstructedNativeCurvatureDualTime.rate O i j τ z :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) (evalVelocity_ae O i j z)
  exact integral_congr_ae he.symm

theorem tested_weak_time_derivative (hr : 0<r) (i j : Fin 4) (z : Test rank b r) :
    Model.HasWeakTimeDerivative (fun t => curvature O i j t z)
      (fun t => ConstructedNativeCurvatureDualTime.rate O i j t z) T := by
  have hd := PrimitiveWeakDerivative.hasWeakTimeDerivative_of_primitive hT.le (evalVelocity O i j z)
    (fun _ ht => eval_primitive O hr i j z ht)
  intro w η hη
  rw [hd w η hη]
  congr 1
  apply integral_congr_ae
  filter_upwards [evalVelocity_ae O i j z] with t ht
  rw [ht]

end
end YangMillsUniqueness.ConstructedNativeCurvatureDualPrimitive
