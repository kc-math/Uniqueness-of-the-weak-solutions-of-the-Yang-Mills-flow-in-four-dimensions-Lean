import YangMillsUniqueness.Analysis.ClosedGroupTimeAction
import YangMillsUniqueness.Analysis.CoulombEvolutionRHS

/-!
# Strong time-space limits under moving group multipliers

Actual orthogonal multiplication is isometric for variable L2 inputs.
Pointwise convergence of the time-dependent gauge factors therefore
passes strong Bochner L2 limits, by dominated convergence on fixed inputs.
-/

namespace YangMillsUniqueness.TemporalGroupActionLimits

noncomputable section
open MeasureTheory Geometry Spatial Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    {μ : Measure Ω} (ν : Measure J)

theorem logarithmic_sub (G : ClosedMatrixGroup rank)
    (Q : J → ClosedGroupLogarithmLp.Value (μ := μ) G) (hQ : StronglyMeasurable Q)
    (V W : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) :
    ClosedGroupTimeAction.action ν G Q hQ (V-W) =
      ClosedGroupTimeAction.action ν G Q hQ V-ClosedGroupTimeAction.action ν G Q hQ W := by
  have hs (q : ClosedGroupLogarithmLp.Value (μ := μ) G) (v w : Lp (MatrixFiber rank) 2 μ) :
      ClosedGroupLogarithmLp.logarithm G q (v-w) =
        ClosedGroupLogarithmLp.logarithm G q v-ClosedGroupLogarithmLp.logarithm G q w := by
    apply Lp.ext
    filter_upwards [ClosedGroupLogarithmLp.logarithm_ae G q (v-w),
      ClosedGroupLogarithmLp.logarithm_ae G q v, ClosedGroupLogarithmLp.logarithm_ae G q w,
      Lp.coeFn_sub v w, Lp.coeFn_sub (ClosedGroupLogarithmLp.logarithm G q v)
        (ClosedGroupLogarithmLp.logarithm G q w)] with x hi hv hw hx ho
    rw [hi, hx, ho]
    change MatrixFiber.transpose (q.val x)*(v x-w x) =
      ClosedGroupLogarithmLp.logarithm G q v x-ClosedGroupLogarithmLp.logarithm G q w x
    rw [hv, hw, mul_sub]
  apply Lp.ext
  filter_upwards [ClosedGroupTimeAction.action_ae ν G Q hQ (V-W),
    ClosedGroupTimeAction.action_ae ν G Q hQ V, ClosedGroupTimeAction.action_ae ν G Q hQ W,
    Lp.coeFn_sub V W, Lp.coeFn_sub (ClosedGroupTimeAction.action ν G Q hQ V)
      (ClosedGroupTimeAction.action ν G Q hQ W)] with t hi hv hw hx ho
  rw [hi, hx, ho]
  change ClosedGroupLogarithmLp.logarithm G (Q t) (V t-W t) =
    ClosedGroupTimeAction.action ν G Q hQ V t-ClosedGroupTimeAction.action ν G Q hQ W t
  rw [hs, hv, hw]

theorem logarithmic_tendsto (G : ClosedMatrixGroup rank)
    (Q : ℕ → J → ClosedGroupLogarithmLp.Value (μ := μ) G)
    (Q₀ : J → ClosedGroupLogarithmLp.Value (μ := μ) G)
    (hQ : ∀ n, StronglyMeasurable (Q n)) (hQ₀ : StronglyMeasurable Q₀)
    (hq : ∀ᵐ t ∂ν, Tendsto (fun n => Q n t) atTop (𝓝 (Q₀ t)))
    {V : ℕ → Lp (Lp (MatrixFiber rank) 2 μ) 2 ν} {V₀ : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν}
    (hv : Tendsto V atTop (𝓝 V₀)) :
    Tendsto (fun n => ClosedGroupTimeAction.action ν G (Q n) (hQ n) (V n)) atTop
      (𝓝 (ClosedGroupTimeAction.action ν G Q₀ hQ₀ V₀)) := by
  have he : Tendsto (fun n => ClosedGroupTimeAction.action ν G (Q n) (hQ n) (V n)-
      ClosedGroupTimeAction.action ν G (Q n) (hQ n) V₀) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [← logarithmic_sub, ClosedGroupTimeAction.norm_action, sub_self, norm_zero] using
      (hv.sub_const V₀).norm
  simpa only [sub_add_cancel, zero_add] using he.add
    (ClosedGroupTimeAction.tendsto_fixed_test ν G Q Q₀ hQ hQ₀ hq V₀)

open OrthogonalCoefficientAction

theorem memLp (Q R : J → Value (rank := rank) (μ := μ))
    (hQ : StronglyMeasurable Q) (hR : StronglyMeasurable R)
    (B : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) :
    MemLp (fun t => action (Q t) (R t) (B t)) 2 ν :=
  (Lp.memLp B).congr_norm
    ((OrthogonalCoefficientLimit.continuous_action (rank := rank) (μ := μ)).comp_stronglyMeasurable
      ((hQ.prodMk hR).prodMk (Lp.stronglyMeasurable B))).aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_action (Q t) (R t) (B t)).symm)

def act (Q R : J → Value (rank := rank) (μ := μ))
    (hQ : StronglyMeasurable Q) (hR : StronglyMeasurable R)
    (B : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν :=
  (memLp ν Q R hQ hR B).toLp (fun t => action (Q t) (R t) (B t))

theorem act_ae (Q R : J → Value (rank := rank) (μ := μ))
    (hQ : StronglyMeasurable Q) (hR : StronglyMeasurable R)
    (B : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) :
    act ν Q R hQ hR B =ᵐ[ν] fun t => action (Q t) (R t) (B t) := MemLp.coeFn_toLp _

theorem norm_act (Q R : J → Value (rank := rank) (μ := μ))
    (hQ : StronglyMeasurable Q) (hR : StronglyMeasurable R)
    (B : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) : ‖act ν Q R hQ hR B‖ = ‖B‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [act_ae ν Q R hQ hR B] with t ht
  rw [ht, norm_action]

theorem act_sub (Q R : J → Value (rank := rank) (μ := μ))
    (hQ : StronglyMeasurable Q) (hR : StronglyMeasurable R)
    (B C : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) :
    act ν Q R hQ hR (B-C) = act ν Q R hQ hR B-act ν Q R hQ hR C := by
  apply Lp.ext
  filter_upwards [act_ae ν Q R hQ hR (B-C), act_ae ν Q R hQ hR B, act_ae ν Q R hQ hR C,
    Lp.coeFn_sub B C, Lp.coeFn_sub (act ν Q R hQ hR B) (act ν Q R hQ hR C)] with t hi hb hc hx ho
  rw [hi, hx, ho]
  change action (Q t) (R t) (B t-C t) = act ν Q R hQ hR B t-act ν Q R hQ hR C t
  rw [action_sub, hb, hc]

theorem tendsto_fixed
    (Q R : ℕ → J → Value (rank := rank) (μ := μ)) (Q₀ R₀ : J → Value (rank := rank) (μ := μ))
    (hQ : ∀ n, StronglyMeasurable (Q n)) (hR : ∀ n, StronglyMeasurable (R n))
    (hQ₀ : StronglyMeasurable Q₀) (hR₀ : StronglyMeasurable R₀)
    (hq : ∀ᵐ t ∂ν, Tendsto (fun n => Q n t) atTop (𝓝 (Q₀ t)))
    (hr : ∀ᵐ t ∂ν, Tendsto (fun n => R n t) atTop (𝓝 (R₀ t)))
    (B : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) :
    Tendsto (fun n => act ν (Q n) (R n) (hQ n) (hR n) B) atTop (𝓝 (act ν Q₀ R₀ hQ₀ hR₀ B)) := by
  have hraw := BoundedMultiplierLimit.tendsto_l2_of_dominated_ae
    (fun n => (memLp ν (Q n) (R n) (hQ n) (hR n) B).aestronglyMeasurable)
    (memLp ν Q₀ R₀ hQ₀ hR₀ B) (Lp.memLp B).norm
    (fun n => Eventually.of_forall fun t => by simpa only [norm_norm] using (norm_action (Q n t) (R n t) (B t)).le)
    (hq.and hr |>.mono fun t ht => OrthogonalCoefficientLimit.tendsto_action ht.1 ht.2 tendsto_const_nhds)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n t => action (Q n t) (R n t) (B t))
    (fun n => memLp ν (Q n) (R n) (hQ n) (hR n) B) _ (memLp ν Q₀ R₀ hQ₀ hR₀ B)).mpr hraw

theorem tendsto_act
    (Q R : ℕ → J → Value (rank := rank) (μ := μ)) (Q₀ R₀ : J → Value (rank := rank) (μ := μ))
    (hQ : ∀ n, StronglyMeasurable (Q n)) (hR : ∀ n, StronglyMeasurable (R n))
    (hQ₀ : StronglyMeasurable Q₀) (hR₀ : StronglyMeasurable R₀)
    (hq : ∀ᵐ t ∂ν, Tendsto (fun n => Q n t) atTop (𝓝 (Q₀ t)))
    (hr : ∀ᵐ t ∂ν, Tendsto (fun n => R n t) atTop (𝓝 (R₀ t)))
    {B : ℕ → Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν} {B₀ : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν}
    (hb : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun n => act ν (Q n) (R n) (hQ n) (hR n) (B n)) atTop (𝓝 (act ν Q₀ R₀ hQ₀ hR₀ B₀)) := by
  have he : Tendsto (fun n => act ν (Q n) (R n) (hQ n) (hR n) (B n)-
      act ν (Q n) (R n) (hQ n) (hR n) B₀) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [← act_sub, norm_act, sub_self, norm_zero] using (hb.sub_const B₀).norm
  simpa only [sub_add_cancel, zero_add] using he.add (tendsto_fixed ν Q R Q₀ R₀ hQ hR hQ₀ hR₀ hq hr B₀)

theorem act_self (Q : J → Value (rank := rank) (μ := μ)) (hQ : StronglyMeasurable Q)
    (B : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) :
    act ν Q Q hQ hQ B = CoulombEvolutionRHS.conjugate ν Q hQ B := by
  apply Lp.ext
  exact (act_ae ν Q Q hQ hQ B).trans (CoulombEvolutionRHS.conjugate_ae ν Q hQ B).symm

end
end YangMillsUniqueness.TemporalGroupActionLimits
