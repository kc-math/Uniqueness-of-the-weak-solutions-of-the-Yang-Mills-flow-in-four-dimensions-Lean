/-
Copyright (c) 2025 Yizheng Zhu. All rights reserved.
Released under Apache 2.0 license; see third_party_licenses/Mathlib-Apache-2.0.txt.
Original author: Yizheng Zhu.
Adapted here to complete real normed spaces and the constructed L2 primitive.
-/
import YangMillsUniqueness.Analysis.PrimitiveWeakDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Almost-everywhere strong derivatives of Bochner primitives

The interval Lebesgue differentiation proof is carried out for a complete
real normed space, including the spatial L2 space used by the gauge limit.
Thus the actual constructed velocity, rather than a separately postulated
pointwise derivative, is the strong time derivative almost everywhere.

The global proof adapts the scalar interval proof in Mathlib's
`MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean`
(Apache-2.0, author Yizheng Zhu) to vector-valued averages.
-/

namespace YangMillsUniqueness.BochnerPrimitiveDerivative

noncomputable section
open MeasureTheory Set Filter Function IsUnifLocDoublingMeasure
open scoped Topology ENNReal
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem ae_hasDerivAt_integral {f : ℝ → H} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, ∀ c, HasDerivAt (fun y => ∫ t in c..y, f t) (f x) x := by
  have hg (x y : ℝ) : IntervalIntegrable f volume x y :=
    intervalIntegrable_iff.mpr <|
      (hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have LDT := (vitaliFamily volume 1).ae_tendsto_average hf
  have hi {a b : ℝ} : (∫ t in Ioc a b, f t) = ∫ t in Icc a b, f t :=
    integral_Icc_eq_integral_Ioc.symm
  filter_upwards [LDT] with x hx
  intro c
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_left)
    filter_upwards [self_mem_nhdsWithin] with y hy
    replace hy : y ≤ x := by grind
    simp [slope, average, intervalIntegral.integral_interval_sub_left, hg,
      intervalIntegral.integral_of_ge, hy, hi]
    rw [← neg_smul, ← inv_neg, neg_sub]
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_right)
    filter_upwards [self_mem_nhdsWithin] with y hy
    replace hy : x ≤ y := by grind
    simp [slope, average, intervalIntegral.integral_interval_sub_left, hg,
      intervalIntegral.integral_of_le, hy, hi]

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The same L2 velocity in a genuine primitive identity is the strong
time derivative almost everywhere in the open time interval. -/
theorem ae_hasDerivAt_of_primitive {a b : ℝ} {A : ℝ → H} {A₀ : H}
    (v : Lp H 2 volume)
    (hprimitive : ∀ t ∈ Icc a b, A t-A₀ = ∫ s in a..t, v s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt A (v t) t := by
  have hv := ae_hasDerivAt_integral ((Lp.memLp v).locallyIntegrable (by norm_num))
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hv] with t ht htt
  have heq : A =ᶠ[𝓝 t] fun u => A₀+∫ s in a..u, v s := by
    filter_upwards [Ioo_mem_nhds htt.1 htt.2] with u hu
    exact (eq_add_of_sub_eq (hprimitive u ⟨hu.1.le, hu.2.le⟩)).trans (add_comm _ _)
  exact ((ht a).const_add A₀).congr_of_eventuallyEq heq

end
end YangMillsUniqueness.BochnerPrimitiveDerivative
