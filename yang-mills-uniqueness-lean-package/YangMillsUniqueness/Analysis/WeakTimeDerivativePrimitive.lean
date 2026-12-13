import YangMillsUniqueness.Analysis.WeakTimeZeroConstant
import YangMillsUniqueness.Analysis.PrimitiveWeakDerivative

/-!
# The actual primitive from the scalar-test weak time derivative

A continuous Hilbert-valued path whose literal `Model` weak time
derivative is a genuine L2 velocity equals the Bochner primitive of that
same velocity, including both endpoints. No primitive identity or
absolute-continuity hypothesis is added to the weak derivative.
-/

namespace YangMillsUniqueness.WeakTimeDerivativePrimitive
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem primitive {T : ℝ} (hT : 0<T) {A : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T)) (v : Lp H 2 volume)
    (hweak : Model.HasWeakTimeDerivative A v T) :
    ∀ t ∈ Icc 0 T, A t-A 0=∫ s in 0..t, v s := by
  let B : ℝ → H := fun t => A 0+∫ s in 0..t, v s
  have hBp : ∀ t ∈ Icc 0 T, B t-A 0=∫ s in 0..t, v s := by
    intro t _
    dsimp [B]
    abel
  have hBc : ContinuousOn B (Icc 0 T) :=
    PrimitiveWeakDerivative.continuousOn_of_primitive hT.le v hBp
  have hBw : Model.HasWeakTimeDerivative B v T :=
    PrimitiveWeakDerivative.hasWeakTimeDerivative_of_primitive hT.le v hBp
  have hpair (w : H) : ∀ t ∈ Icc 0 T, inner ℝ (A t-B t) w=0 := by
    let f : ℝ → ℝ := fun t => inner ℝ (A t-B t) w
    have hfc : ContinuousOn f (Icc 0 T) := (hA.sub hBc).inner continuousOn_const
    have hfw : ∀ η, Model.IsTimeTest T η →
        (∫ t in Icc 0 T, f t*deriv η t)=0 := by
      intro η hη
      have hη₁ : ContDiff ℝ 1 η := hη.1.of_le (by simp)
      have hd : Continuous (deriv η) := hη₁.continuous_deriv_one
      have ha : IntegrableOn (fun t => inner ℝ (A t) w*deriv η t) (Icc 0 T) :=
        ((hA.inner continuousOn_const).mul hd.continuousOn).integrableOn_compact isCompact_Icc
      have hb : IntegrableOn (fun t => inner ℝ (B t) w*deriv η t) (Icc 0 T) :=
        ((hBc.inner continuousOn_const).mul hd.continuousOn).integrableOn_compact isCompact_Icc
      calc
        _ = (∫ t in Icc 0 T, inner ℝ (A t) w*deriv η t)-
            ∫ t in Icc 0 T, inner ℝ (B t) w*deriv η t := by
          simp only [f,inner_sub_left,sub_mul]
          exact integral_sub ha hb
        _ = 0 := by rw [hweak w η hη,hBw w η hη,sub_self]
    intro t ht
    have he := WeakTimeZeroConstant.eq_initial hT hfc hfw t ht
    simpa [f,B] using he
  intro t ht
  have he : A t=B t := by
    apply sub_eq_zero.mp
    exact inner_self_eq_zero.mp (hpair (A t-B t) t ht)
  rw [he]
  exact hBp t ht

theorem absolutelyContinuous {T : ℝ} (hT : 0<T) {A : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T)) (v : Lp H 2 volume)
    (hweak : Model.HasWeakTimeDerivative A v T) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval A 0 T :=
  PrimitiveWeakDerivative.absolutelyContinuousOnInterval_of_primitive v
    (primitive hT hA v hweak)

end
end YangMillsUniqueness.WeakTimeDerivativePrimitive
