import YangMillsUniqueness.Analysis.WeakTimeDerivativePrimitive
import YangMillsUniqueness.Analysis.L2ZeroExtension

/-!
# Actual interval L2 velocities and the weak-solution primitive

The interval L2 velocity in the literal temporal weak-solution model is
extended by zero to a genuine global L2 class. Its weak derivative and
Bochner primitive are proved to agree with the original velocity.
This is a temporal implication; it does not realize the bundle geometry
or prove the Yang--Mills comparison estimates.
-/

namespace YangMillsUniqueness.RestrictedWeakTimePrimitive
noncomputable section
open MeasureTheory Set
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {H : Type*} [NormedAddCommGroup H]

def velocity {T : ℝ} {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) : Lp H 2 (volume : Measure ℝ) :=
  L2ZeroExtension.extend volume (Icc 0 T) measurableSet_Icc (hv.toLp v)

theorem velocity_ae {T : ℝ} {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    velocity hv =ᵐ[volume.restrict (Icc 0 T)] v :=
  (L2ZeroExtension.extend_ae_restrict volume (Icc 0 T) measurableSet_Icc
    (hv.toLp v)).trans hv.coeFn_toLp

theorem norm_velocity {T : ℝ} {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    ‖velocity hv‖=‖hv.toLp v‖ :=
  L2ZeroExtension.norm_extend volume (Icc 0 T) measurableSet_Icc (hv.toLp v)

variable [InnerProductSpace ℝ H]

theorem weak_derivative {T : ℝ} {A v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative A (velocity hv) T := by
  intro w η hη
  rw [hweak w η hη]
  congr 1
  apply integral_congr_ae
  filter_upwards [velocity_ae hv] with t ht
  rw [ht]

variable [CompleteSpace H]

theorem primitive {T : ℝ} (hT : 0<T) {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T) :
    ∀ t ∈ Icc 0 T, A t-A 0=∫ s in 0..t, v s := by
  intro t ht
  have hp := WeakTimeDerivativePrimitive.primitive hT hA (velocity hv)
    (weak_derivative hv hweak) t ht
  rw [hp,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  exact ae_restrict_of_ae_restrict_of_subset
    (show Ioc (0 : ℝ) t ⊆ Icc 0 T from fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩)
    (velocity_ae hv)

theorem absolutelyContinuous {T : ℝ} (hT : 0<T) {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval A 0 T :=
  WeakTimeDerivativePrimitive.absolutelyContinuous hT hA (velocity hv)
    (weak_derivative hv hweak)

end
end YangMillsUniqueness.RestrictedWeakTimePrimitive

namespace YangMillsUniqueness.Model.StruweTemporalSolution
noncomputable section
open MeasureTheory Set
variable {Conn H F Test H1 : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem primitive {S : Model.WeakFlowSetting Conn H F Test H1} {A0 : H1} {T : ℝ}
    (A : Model.StruweTemporalSolution S A0 T) (hT : 0<T) :
    ∀ t ∈ Icc 0 T, S.coefficient (A.connection t)-S.coefficient (A.connection 0)=
      ∫ s in 0..t, A.velocity s :=
  RestrictedWeakTimePrimitive.primitive hT A.connection_continuous
    A.velocity_square_integrable A.weak_time_derivative

theorem absolutelyContinuous {S : Model.WeakFlowSetting Conn H F Test H1}
    {A0 : H1} {T : ℝ} (A : Model.StruweTemporalSolution S A0 T) (hT : 0<T) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
      (fun t => S.coefficient (A.connection t)) 0 T :=
  RestrictedWeakTimePrimitive.absolutelyContinuous hT A.connection_continuous
    A.velocity_square_integrable A.weak_time_derivative

end
end YangMillsUniqueness.Model.StruweTemporalSolution
