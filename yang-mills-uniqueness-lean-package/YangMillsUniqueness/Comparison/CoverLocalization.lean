import YangMillsUniqueness.Comparison.FiniteCover
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Normalized squared cutoffs and local overlap comparisons

The finite cover and cutoffs are actual sets and scalar functions. Their
geometric construction is a separate task. Normalization is proved on the
covered set; outside it all zero-extended local quantities vanish. Only
comparisons on actual pairwise overlaps are required. The constant is the
full cardinality of the index set, with no unproved multiplicity improvement.
-/

namespace YangMillsUniqueness.Comparison
noncomputable section
open MeasureTheory Set

variable {I X : Type*} [Fintype I]

/-- Cutoff data with a plateau covering every point in the union. -/
structure CutoffCover (I X : Type*) [Fintype I] where
  domain : I → Set X
  cutoff : I → X → ℝ
  nonneg : ∀ i x, 0 ≤ cutoff i x
  le_one : ∀ i x, cutoff i x ≤ 1
  vanishes : ∀ i x, x ∉ domain i → cutoff i x = 0
  plateau : ∀ x, (∃ i, x ∈ domain i) → ∃ j, cutoff j x = 1

namespace CutoffCover

variable (C : CutoffCover I X)

def denominator (x : X) : ℝ := ∑ i, C.cutoff i x ^ 2

def weight (i : I) (x : X) : ℝ := C.cutoff i x ^ 2 / C.denominator x

theorem denominator_nonneg (x : X) : 0 ≤ C.denominator x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (C.cutoff i x))

theorem one_le_denominator (x : X) (hx : ∃ i, x ∈ C.domain i) :
    1 ≤ C.denominator x := by
  obtain ⟨j, hj⟩ := C.plateau x hx
  have h := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => sq_nonneg (C.cutoff i x))
    (Finset.mem_univ j)
  simpa only [hj, one_pow, denominator] using h

theorem weight_nonneg (i : I) (x : X) : 0 ≤ C.weight i x :=
  div_nonneg (sq_nonneg _) (C.denominator_nonneg x)

theorem sum_weight (x : X) (hx : ∃ i, x ∈ C.domain i) :
    ∑ i, C.weight i x = 1 := by
  have hd : C.denominator x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (C.one_le_denominator x hx))
  simp only [weight, ← Finset.sum_div]
  exact div_self hd

theorem weight_eq_zero_of_not_mem (i : I) (x : X) (hx : x ∉ C.domain i) :
    C.weight i x = 0 := by simp [weight, C.vanishes i x hx]

theorem mem_of_weight_ne_zero (i : I) (x : X) (hw : C.weight i x ≠ 0) :
    x ∈ C.domain i := by
  by_contra hx
  exact hw (C.weight_eq_zero_of_not_mem i x hx)

theorem weight_le_cutoff_sq (i : I) (x : X) : C.weight i x ≤ C.cutoff i x ^ 2 := by
  by_cases hx : ∃ j, x ∈ C.domain j
  · exact div_le_self (sq_nonneg _) (C.one_le_denominator x hx)
  · have hi : x ∉ C.domain i := fun hi => hx ⟨i, hi⟩
    simp [C.weight_eq_zero_of_not_mem i x hi, C.vanishes i x hi]

/-- Extend each local energy by zero outside its own domain. -/
def localEnergy (e : I → X → ℝ) (i : I) : X → ℝ := (C.domain i).indicator (e i)

/-- Extend each local overlap error by zero outside the actual intersection. -/
def overlapError (Q : I → I → X → ℝ) (i j : I) : X → ℝ :=
  (C.domain i ∩ C.domain j).indicator (Q i j)

theorem localEnergy_nonneg (e : I → X → ℝ) (x : X)
    (he : ∀ i, x ∈ C.domain i → 0 ≤ e i x) (i : I) :
    0 ≤ C.localEnergy e i x := by
  classical
  by_cases hx : x ∈ C.domain i
  · simpa only [localEnergy, indicator_of_mem hx] using he i hx
  · simp only [localEnergy, indicator_of_notMem hx, le_refl]

theorem overlapError_nonneg (Q : I → I → X → ℝ) (x : X)
    (hQ : ∀ i j, x ∈ C.domain i ∩ C.domain j → 0 ≤ Q i j x) (i j : I) :
    0 ≤ C.overlapError Q i j x := by
  classical
  by_cases hx : x ∈ C.domain i ∩ C.domain j
  · simpa only [overlapError, indicator_of_mem hx] using hQ i j hx
  · simp only [overlapError, indicator_of_notMem hx, le_refl]

/-- Convert overlap-only comparisons to the hypotheses of the finite
weighted transfer theorem. No comparison outside an overlap is assumed. -/
theorem zero_extended_comparison (e : I → X → ℝ) (Q : I → I → X → ℝ)
    (x : X) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : ∀ i, x ∈ C.domain i → 0 ≤ e i x)
    (hQ : ∀ i j, x ∈ C.domain i ∩ C.domain j → 0 ≤ Q i j x)
    (hcomp : ∀ i j, x ∈ C.domain i ∩ C.domain j →
      e i x ≤ A * e j x + B * Q i j x) :
    ∀ i j, C.weight j x ≠ 0 →
      C.localEnergy e i x ≤ A * C.localEnergy e j x + B * C.overlapError Q i j x := by
  intro i j hw
  have hj := C.mem_of_weight_ne_zero j x hw
  by_cases hi : x ∈ C.domain i
  · have hij : x ∈ C.domain i ∩ C.domain j := ⟨hi, hj⟩
    simpa only [localEnergy, overlapError, indicator_of_mem hi, indicator_of_mem hj,
      indicator_of_mem hij] using hcomp i j hij
  · rw [localEnergy, indicator_of_notMem hi]
    exact add_nonneg (mul_nonneg hA (C.localEnergy_nonneg e x he j))
      (mul_nonneg hB (C.overlapError_nonneg Q x hQ i j))

/-- The normalized-weight transfer with raw local data and overlap support. -/
theorem normalized_overlap_transfer (e : I → X → ℝ) (Q : I → I → X → ℝ)
    (x : X) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : ∀ i, x ∈ C.domain i → 0 ≤ e i x)
    (hQ : ∀ i j, x ∈ C.domain i ∩ C.domain j → 0 ≤ Q i j x)
    (hcomp : ∀ i j, x ∈ C.domain i ∩ C.domain j →
      e i x ≤ A * e j x + B * Q i j x) :
    (∑ i, C.localEnergy e i x) ≤
      (Fintype.card I : ℝ) * A * (∑ j, C.weight j x * C.localEnergy e j x) +
        B * ∑ i, ∑ j, C.overlapError Q i j x := by
  by_cases hx : ∃ i, x ∈ C.domain i
  · exact weighted_overlap_transfer (fun i => C.weight i x)
      (fun i => C.localEnergy e i x) (fun i j => C.overlapError Q i j x)
      (fun j => C.weight_nonneg j x) (C.sum_weight x hx)
      (fun i j => C.overlapError_nonneg Q x hQ i j) hB
      (C.zero_extended_comparison e Q x hA hB he hQ hcomp)
  · have hezero (i : I) : C.localEnergy e i x = 0 :=
      indicator_of_notMem (fun hi => hx ⟨i, hi⟩) _
    have hQzero (i j : I) : C.overlapError Q i j x = 0 :=
      indicator_of_notMem (fun hij => hx ⟨i, hij.1⟩) _
    simp only [hezero, hQzero, mul_zero, Finset.sum_const_zero, add_zero, le_refl]

/-- Replace normalized weights by the original squared cutoffs. -/
theorem cutoff_overlap_transfer (e : I → X → ℝ) (Q : I → I → X → ℝ)
    (x : X) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : ∀ i, x ∈ C.domain i → 0 ≤ e i x)
    (hQ : ∀ i j, x ∈ C.domain i ∩ C.domain j → 0 ≤ Q i j x)
    (hcomp : ∀ i j, x ∈ C.domain i ∩ C.domain j →
      e i x ≤ A * e j x + B * Q i j x) :
    (∑ i, C.localEnergy e i x) ≤
      (Fintype.card I : ℝ) * A * (∑ j, C.cutoff j x ^ 2 * C.localEnergy e j x) +
        B * ∑ i, ∑ j, C.overlapError Q i j x := by
  apply (C.normalized_overlap_transfer e Q x hA hB he hQ hcomp).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hA)
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
    (C.weight_le_cutoff_sq j x) (C.localEnergy_nonneg e x he j))

/-- Actual integral comparison. Local energies and errors are zero-extended;
the only pointwise comparison premise is on the indicated intersection. -/
theorem integrated_cutoff_overlap_transfer [MeasurableSpace X] (μ : Measure X)
    (e : I → X → ℝ) (Q : I → I → X → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hei : ∀ i, Integrable (C.localEnergy e i) μ)
    (hφei : ∀ i, Integrable (fun x => C.cutoff i x ^ 2 * C.localEnergy e i x) μ)
    (hQi : ∀ i j, Integrable (C.overlapError Q i j) μ)
    (he : ∀ᵐ x ∂μ, ∀ i, x ∈ C.domain i → 0 ≤ e i x)
    (hQ : ∀ᵐ x ∂μ, ∀ i j, x ∈ C.domain i ∩ C.domain j → 0 ≤ Q i j x)
    (hcomp : ∀ᵐ x ∂μ, ∀ i j, x ∈ C.domain i ∩ C.domain j →
      e i x ≤ A * e j x + B * Q i j x) :
    (∑ i, ∫ x, C.localEnergy e i x ∂μ) ≤
      (Fintype.card I : ℝ) * A *
        (∑ j, ∫ x, C.cutoff j x ^ 2 * C.localEnergy e j x ∂μ) +
      B * ∑ i, ∑ j, ∫ x, C.overlapError Q i j x ∂μ := by
  have hsumE : Integrable (fun x => ∑ i, C.localEnergy e i x) μ :=
    integrable_finsetSum _ (fun i _ => hei i)
  have hsumWE : Integrable (fun x => ∑ j, C.cutoff j x ^ 2 * C.localEnergy e j x) μ :=
    integrable_finsetSum _ (fun j _ => hφei j)
  have hsumQ : Integrable (fun x => ∑ i, ∑ j, C.overlapError Q i j x) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hQi i j))
  have hpoint : ∀ᵐ x ∂μ, (∑ i, C.localEnergy e i x) ≤
      (Fintype.card I : ℝ) * A * (∑ j, C.cutoff j x ^ 2 * C.localEnergy e j x) +
        B * ∑ i, ∑ j, C.overlapError Q i j x := by
    filter_upwards [he, hQ, hcomp] with x hex hQx hcx
    exact C.cutoff_overlap_transfer e Q x hA hB hex hQx hcx
  have h := integral_mono_ae hsumE
    ((hsumWE.const_mul ((Fintype.card I : ℝ) * A)).add (hsumQ.const_mul B)) hpoint
  simpa only [Pi.add_apply,
    integral_add (hsumWE.const_mul ((Fintype.card I : ℝ) * A)) (hsumQ.const_mul B),
    integral_const_mul, integral_finsetSum _ (fun i _ => hei i),
    integral_finsetSum _ (fun j _ => hφei j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hQi i j)),
    integral_finsetSum _ (fun j _ => hQi _ j)] using h

end CutoffCover
end
end YangMillsUniqueness.Comparison
