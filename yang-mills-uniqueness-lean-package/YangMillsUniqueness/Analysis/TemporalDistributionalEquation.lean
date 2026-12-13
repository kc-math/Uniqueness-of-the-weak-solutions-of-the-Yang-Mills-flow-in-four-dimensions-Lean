import YangMillsUniqueness.Analysis.PrimitiveWeakDerivative
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The distributional flow equation and the velocity variational equation
are equivalent for the literal weak temporal derivative. All integrability
needed to split the integrals is derived from the displayed continuity and
L2 hypotheses. Adding a fixed reference field preserves that derivative. -/

namespace YangMillsUniqueness.TemporalDistributionalEquation
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem velocity_pairing_integrable {T : ℝ} {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) (w : H) {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc 0 T)) :
    IntegrableOn (fun t => inner ℝ (v t) w * η t) (Icc 0 T) := by
  have hi : IntegrableOn v (Icc 0 T) := hv.integrable (by norm_num)
  have hp : IntegrableOn (fun t => inner ℝ (v t) w) (Icc 0 T) := hi.inner_const w
  exact hp.mul_continuousOn hη isCompact_Icc

theorem distributional_iff_variational {T : ℝ} {A v : ℝ → H} {f η : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : Model.HasWeakTimeDerivative A v T)
    (hf : IntegrableOn f (Icc 0 T)) (w : H) (hη : Model.IsTimeTest T η) :
    ((∫ t in Icc 0 T, inner ℝ (A t) w * deriv η t - f t * η t)=0) ↔
      ((∫ t in Icc 0 T, (inner ℝ (v t) w + f t) * η t)=0) := by
  have hd : Continuous (deriv η) := (hη.1.of_le (by simp) : ContDiff ℝ 1 η).continuous_deriv_one
  have hAi : IntegrableOn (fun t => inner ℝ (A t) w * deriv η t) (Icc 0 T) :=
    ((hA.inner continuousOn_const).mul hd.continuousOn).integrableOn_compact isCompact_Icc
  have hvi := velocity_pairing_integrable hv w hη.1.continuous.continuousOn
  have hfi := hf.mul_continuousOn hη.1.continuous.continuousOn isCompact_Icc
  rw [integral_sub hAi hfi,hw w η hη]
  simp_rw [add_mul]
  rw [integral_add hvi hfi]
  constructor <;> intro h <;> linarith

theorem integral_time_test_derivative {T : ℝ} (hT : 0 ≤ T) {η : ℝ → ℝ}
    (hη : Model.IsTimeTest T η) : (∫ t in Icc 0 T, deriv η t)=0 := by
  have hη₁ : ContDiff ℝ 1 η := hη.1.of_le (by simp)
  have hη0 : η 0=0 := image_eq_zero_of_notMem_tsupport (fun h => (hη.2.2 h).1.false)
  have hηT : η T=0 := image_eq_zero_of_notMem_tsupport (fun h => (hη.2.2 h).2.false)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_deriv_eq_sub (fun _ _ => hη₁.differentiable_one _)
      (hη₁.continuous_deriv_one.intervalIntegrable 0 T),hη0,hηT,sub_self]

theorem add_reference {T : ℝ} (hT : 0 ≤ T) {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T)) (hw : Model.HasWeakTimeDerivative A v T) (R : H) :
    Model.HasWeakTimeDerivative (fun t => R+A t) v T := by
  intro w η hη
  have hd : Continuous (deriv η) := (hη.1.of_le (by simp) : ContDiff ℝ 1 η).continuous_deriv_one
  have hRi : IntegrableOn (fun t => inner ℝ R w * deriv η t) (Icc 0 T) :=
    (continuous_const.mul hd).integrableOn_Icc
  have hAi : IntegrableOn (fun t => inner ℝ (A t) w * deriv η t) (Icc 0 T) :=
    ((hA.inner continuousOn_const).mul hd.continuousOn).integrableOn_compact isCompact_Icc
  simp_rw [inner_add_left,add_mul]
  rw [integral_add hRi hAi,integral_const_mul,integral_time_test_derivative hT hη,
    mul_zero,zero_add,hw w η hη]

end
end YangMillsUniqueness.TemporalDistributionalEquation
