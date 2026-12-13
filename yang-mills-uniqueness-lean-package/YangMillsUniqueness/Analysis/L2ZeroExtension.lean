import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual zero extension of restricted Bochner L2 classes

The extension preserves the norm, agrees with the original class on the
restricted set and has the same integrals on measurable subsets. It does
not extend a spatial weak derivative across a boundary.
-/

namespace YangMillsUniqueness.L2ZeroExtension

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (μ : Measure Ω) (U : Set Ω) (hU : MeasurableSet U)
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def extend (q : Lp H 2 (μ.restrict U)) : Lp H 2 μ :=
  ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp q)).toLp (U.indicator q)

theorem extend_ae (q : Lp H 2 (μ.restrict U)) : extend μ U hU q =ᵐ[μ] U.indicator q := MemLp.coeFn_toLp _

theorem extend_ae_restrict (q : Lp H 2 (μ.restrict U)) : extend μ U hU q =ᵐ[μ.restrict U] q := by
  filter_upwards [ae_restrict_of_ae (extend_ae μ U hU q), self_mem_ae_restrict hU] with x hx hxu
  exact hx.trans (indicator_of_mem hxu q)

theorem norm_extend (q : Lp H 2 (μ.restrict U)) : ‖extend μ U hU q‖ = ‖q‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (extend_ae μ U hU q), eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]

variable [NormedSpace ℝ H]

theorem restrict_extend (q : Lp H 2 (μ.restrict U)) :
    LpToLpRestrictCLM Ω H ℝ μ 2 U (extend μ U hU q) = q :=
  Lp.ext ((LpToLpRestrictCLM_coeFn ℝ U (extend μ U hU q)).trans (extend_ae_restrict μ U hU q))

theorem integral_subset (q : Lp H 2 (μ.restrict U)) {V : Set Ω} (hV : MeasurableSet V) (hVU : V ⊆ U) :
    (∫ x in V, extend μ U hU q x ∂μ) = ∫ x in V, q x ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (extend_ae μ U hU q), self_mem_ae_restrict hV] with x hx hxV
  exact hx.trans (indicator_of_mem (hVU hxV) q)

end
end YangMillsUniqueness.L2ZeroExtension
