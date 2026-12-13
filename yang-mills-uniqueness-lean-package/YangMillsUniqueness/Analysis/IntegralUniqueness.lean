import YangMillsUniqueness.Analysis.Absorption
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An integral contraction with an integrable coefficient

The coefficient is genuinely integrable, not assumed bounded or continuous.
On a sufficiently short interval this replaces the last Gronwall invocation.
All analytical inequalities remain explicit hypotheses.
-/

open Set MeasureTheory

namespace YangMillsUniqueness

/-- A continuous nonnegative function on a compact set vanishes under an
integral contraction whose total coefficient mass is less than one. -/
theorem eq_zero_of_integral_contraction
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {E h : α → ℝ} {C : ℝ}
    (hs : IsCompact s) (hsmeas : MeasurableSet s)
    (hEcont : ContinuousOn E s) (hE : ∀ t ∈ s, 0 ≤ E t)
    (hh : ∀ t ∈ s, 0 ≤ h t)
    (hhint : IntegrableOn h s μ)
    (hhEint : IntegrableOn (fun t => h t * E t) s μ)
    (hC : 0 ≤ C) (hsmall : C * (∫ t in s, h t ∂μ) < 1)
    (hbound : ∀ t ∈ s, E t ≤ C * (∫ u in s, h u * E u ∂μ)) :
    ∀ t ∈ s, E t = 0 := by
  by_cases hne : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := hs.exists_isMaxOn hne hEcont
    have hmono : (∫ u in s, h u * E u ∂μ) ≤
        (∫ u in s, h u * E m ∂μ) := by
      apply setIntegral_mono_on hhEint (hhint.mul_const (E m)) hsmeas
      intro u hu
      exact mul_le_mul_of_nonneg_left (hmax hu) (hh u hu)
    have hmass : (∫ u in s, h u * E m ∂μ) =
        (∫ u in s, h u ∂μ) * E m := by
      rw [integral_mul_const]
    have hmcontract : E m ≤ (C * (∫ u in s, h u ∂μ)) * E m := by
      calc
        E m ≤ C * (∫ u in s, h u * E u ∂μ) := hbound m hm
        _ ≤ C * (∫ u in s, h u * E m ∂μ) :=
          mul_le_mul_of_nonneg_left hmono hC
        _ = (C * (∫ u in s, h u ∂μ)) * E m := by rw [hmass, mul_assoc]
    have hmzero := eq_zero_of_le_small_mul (hE m hm) hsmall hmcontract
    intro t ht
    exact le_antisymm (hmzero ▸ hmax ht) (hE t ht)
  · intro t ht
    exact (hne ⟨t, ht⟩).elim

/-- Prefix integrals are bounded by the full integral for a nonnegative integrand. -/
theorem prefix_integral_le {E h : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Icc 0 T)
    (hint : IntegrableOn (fun u => h u * E u) (Icc 0 T))
    (hnonneg : ∀ u ∈ Icc 0 T, 0 ≤ h u * E u) :
    (∫ u in Icc 0 t, h u * E u) ≤ (∫ u in Icc 0 T, h u * E u) := by
  apply setIntegral_mono_set hint
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnonneg)
  · exact Filter.Eventually.of_forall (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩)

/-- The homogeneous integral uniqueness argument in the form used in (4.61).

The small total mass can be arranged by shrinking the time interval after
integrability and a uniform bound for `1 + t K(t)` have been established.
-/
theorem eq_zero_of_prefix_integral_contraction {E h : ℝ → ℝ} {T C : ℝ}
    (hEcont : ContinuousOn E (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hh : ∀ t ∈ Icc 0 T, 0 ≤ h t)
    (hhint : IntegrableOn h (Icc 0 T))
    (hhEint : IntegrableOn (fun t => h t * E t) (Icc 0 T))
    (hC : 0 ≤ C) (hsmall : C * (∫ t in Icc 0 T, h t) < 1)
    (hbound : ∀ t ∈ Icc 0 T, E t ≤ C * (∫ u in Icc 0 t, h u * E u)) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  apply eq_zero_of_integral_contraction isCompact_Icc measurableSet_Icc
    hEcont hE hh hhint hhEint hC hsmall
  intro t ht
  exact (hbound t ht).trans <| mul_le_mul_of_nonneg_left
    (prefix_integral_le ht hhEint (fun u hu => mul_nonneg (hh u hu) (hE u hu))) hC

/-- A bounded variable prefactor causes no new regularity requirement. -/
theorem eq_zero_of_bounded_prefactor {E h q : ℝ → ℝ} {T C B : ℝ}
    (hEcont : ContinuousOn E (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hh : ∀ t ∈ Icc 0 T, 0 ≤ h t)
    (hhint : IntegrableOn h (Icc 0 T))
    (hhEint : IntegrableOn (fun t => h t * E t) (Icc 0 T))
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hq : ∀ t ∈ Icc 0 T, q t ≤ B)
    (hsmall : (C * B) * (∫ t in Icc 0 T, h t) < 1)
    (hbound : ∀ t ∈ Icc 0 T, E t ≤ C * q t * (∫ u in Icc 0 t, h u * E u)) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  apply eq_zero_of_prefix_integral_contraction hEcont hE hh hhint hhEint
    (mul_nonneg hC hB) hsmall
  intro t ht
  have hI : 0 ≤ ∫ u in Icc 0 t, h u * E u := by
    apply setIntegral_nonneg measurableSet_Icc
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    exact mul_nonneg (hh u huT) (hE u huT)
  exact (hbound t ht).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hq t ht) hC) hI

end YangMillsUniqueness
