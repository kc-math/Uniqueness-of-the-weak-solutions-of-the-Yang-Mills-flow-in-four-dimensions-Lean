import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrability and exact multiplicity bounds on a finite measurable cover. -/

namespace YangMillsUniqueness.Geometry.FiniteCoverIntegral
noncomputable section
open MeasureTheory Set
open scoped BigOperators
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
  (μ : Measure X) (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i))
  (hcover : ∀ x, ∃ i, x ∈ U i) (f : X → ℝ)

include hcover in
theorem integrable (hf : ∀ i, IntegrableOn f (U i) μ) : Integrable f μ := by
  have h : (⋃ i, U i) = univ := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (hcover x)
  rw [← integrableOn_univ, ← h, integrableOn_finite_iUnion]
  exact hf

include hcover hU in
theorem bounds (hf : ∀ i, IntegrableOn f (U i) μ) (hpos : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ ∑ i : ι, ∫ x in U i, f x ∂μ ∧
      (∑ i : ι, ∫ x in U i, f x ∂μ) ≤ (Fintype.card ι : ℝ) * ∫ x, f x ∂μ := by
  classical
  have hg := integrable μ U hcover f hf
  have hi (i : ι) : Integrable ((U i).indicator f) μ := (hf i).integrable_indicator (hU i)
  constructor
  · have hp (x : X) : f x ≤ ∑ i : ι, (U i).indicator f x := by
      obtain ⟨i, hx⟩ := hcover x
      calc
        f x = (U i).indicator f x := (indicator_of_mem hx f).symm
        _ ≤ _ := Finset.single_le_sum (fun j _ => indicator_nonneg (fun x _ => hpos x) _) (Finset.mem_univ i)
    have he : (∫ x, (∑ i : ι, (U i).indicator f x) ∂μ) = ∑ i : ι, ∫ x in U i, f x ∂μ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact Finset.sum_congr rfl (fun i _ => integral_indicator (hU i))
    exact (integral_mono hg (integrable_finsetSum _ (fun i _ => hi i)) hp).trans_eq he
  · calc
      _ ≤ ∑ _i : ι, ∫ x, f x ∂μ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← integral_indicator (hU i)]
        apply integral_mono (hi i) hg
        intro x
        by_cases hx : x ∈ U i
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          exact hpos x
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end YangMillsUniqueness.Geometry.FiniteCoverIntegral
