import YangMillsUniqueness.Analysis.L2ZeroExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Actual zero extension at every Lp exponent, including infinity.
The norm is preserved, and matching representatives at two exponents
remain the same almost everywhere after extension. No weak derivative
across a boundary is asserted here. -/

namespace YangMillsUniqueness.LpZeroExtension
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
  (p : ℝ≥0∞)

def extend (q : Lp H p (μ.restrict U)) : Lp H p μ :=
  ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp q)).toLp (U.indicator q)

theorem extend_ae (q : Lp H p (μ.restrict U)) : extend μ U hU p q =ᵐ[μ] U.indicator q :=
  MemLp.coeFn_toLp _

theorem extend_ae_restrict (q : Lp H p (μ.restrict U)) :
    extend μ U hU p q =ᵐ[μ.restrict U] q := by
  filter_upwards [ae_restrict_of_ae (extend_ae μ U hU p q),self_mem_ae_restrict hU] with x he hx
  exact he.trans (indicator_of_mem hx q)

theorem norm_extend (q : Lp H p (μ.restrict U)) : ‖extend μ U hU p q‖=‖q‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (extend_ae μ U hU p q),eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]

theorem support {K : Set X} (q : Lp H p (μ.restrict U))
    (hs : ∀ᵐ x ∂μ.restrict U, x∉K → q x=0) :
    ∀ᵐ x ∂μ, x∉K → extend μ U hU p q x=0 := by
  have hs' := (ae_restrict_iff' hU).mp hs
  filter_upwards [extend_ae μ U hU p q,hs'] with x he hx
  intro hn
  rw [he]
  by_cases hu : x∈U
  · rw [indicator_of_mem hu q]
    exact hx hu hn
  · exact indicator_of_notMem hu q

theorem compatible {s : ℝ≥0∞}
    (q : Lp H p (μ.restrict U)) (z : Lp H s (μ.restrict U))
    (hq : q =ᵐ[μ.restrict U] z) : extend μ U hU p q =ᵐ[μ] extend μ U hU s z := by
  have hs := (ae_restrict_iff' hU).mp hq
  filter_upwards [extend_ae μ U hU p q,extend_ae μ U hU s z,hs] with x hq' hz' he
  rw [hq',hz']
  by_cases hx : x∈U
  · rw [indicator_of_mem hx q,indicator_of_mem hx z,he hx]
  · rw [indicator_of_notMem hx q,indicator_of_notMem hx z]

omit p in
theorem two_eq (q : Lp H 2 (μ.restrict U)) :
    extend μ U hU 2 q=L2ZeroExtension.extend μ U hU q := rfl

end
end YangMillsUniqueness.LpZeroExtension
