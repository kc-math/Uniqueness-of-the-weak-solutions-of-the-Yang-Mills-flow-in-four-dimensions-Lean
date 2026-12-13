import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From overlap comparisons to integrated finite-cover estimates

The weights are a finite nonnegative partition of unity. The pointwise
comparison is only needed when the corresponding weight is nonzero. The
proof sums these comparisons and integrates, retaining the overlap error.

The geometric construction of the cover and the pointwise curvature
comparison from gauge covariance are separate from this measure-theoretic
step. In the paper the weights are normalized squared cutoffs.
-/

open MeasureTheory

namespace YangMillsUniqueness.Comparison

variable {I : Type*} [Fintype I]

/-- The finite partition step in the transfer estimate. -/
theorem weighted_overlap_transfer
    (w e : I → ℝ) (Q : I → I → ℝ) {A B : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hQ : ∀ i j, 0 ≤ Q i j) (hB : 0 ≤ B)
    (hcomparison : ∀ i j, w j ≠ 0 → e i ≤ A * e j + B * Q i j) :
    (∑ i, e i) ≤ (Fintype.card I : ℝ) * A * (∑ j, w j * e j) +
      B * ∑ i, ∑ j, Q i j := by
  have hwone (j : I) : w j ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
  have hlocal (i : I) : e i ≤ A * (∑ j, w j * e j) + B * ∑ j, Q i j := by
    have hpoint (j : I) : w j * e i ≤ A * (w j * e j) + B * Q i j := by
      by_cases hj : w j = 0
      · simp only [hj, zero_mul, mul_zero, zero_add]
        exact mul_nonneg hB (hQ i j)
      · calc
          w j * e i ≤ w j * (A * e j + B * Q i j) :=
            mul_le_mul_of_nonneg_left (hcomparison i j hj) (hw j)
          _ = A * (w j * e j) + B * (w j * Q i j) := by ring
          _ ≤ A * (w j * e j) + B * Q i j := by
            apply add_le_add_right
            exact mul_le_mul_of_nonneg_left
              (by simpa using mul_le_mul_of_nonneg_right (hwone j) (hQ i j)) hB
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
    simpa only [← Finset.sum_mul, hsum, one_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] using h
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlocal i)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, mul_assoc] using h

/-- Actual integral transfer over a finite cover. All quantities are spatial
integrals; no pre-integrated energy inequality is assumed. -/
theorem integrated_overlap_transfer
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w e : I → X → ℝ) (Q : I → I → X → ℝ) {A B : ℝ}
    (he : ∀ i, Integrable (e i) μ)
    (hwe : ∀ i, Integrable (fun x => w i x * e i x) μ)
    (hQi : ∀ i j, Integrable (Q i j) μ)
    (hw : ∀ᵐ x ∂μ, ∀ j, 0 ≤ w j x)
    (hsum : ∀ᵐ x ∂μ, ∑ j, w j x = 1)
    (hQ : ∀ᵐ x ∂μ, ∀ i j, 0 ≤ Q i j x) (hB : 0 ≤ B)
    (hcomparison : ∀ᵐ x ∂μ, ∀ i j,
      w j x ≠ 0 → e i x ≤ A * e j x + B * Q i j x) :
    (∑ i, ∫ x, e i x ∂μ) ≤
      (Fintype.card I : ℝ) * A * (∑ j, ∫ x, w j x * e j x ∂μ) +
        B * ∑ i, ∑ j, ∫ x, Q i j x ∂μ := by
  have hsumE : Integrable (fun x => ∑ i, e i x) μ :=
    integrable_finsetSum _ (fun i _ => he i)
  have hsumWE : Integrable (fun x => ∑ j, w j x * e j x) μ :=
    integrable_finsetSum _ (fun j _ => hwe j)
  have hsumQ : Integrable (fun x => ∑ i, ∑ j, Q i j x) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hQi i j))
  have hpoint : ∀ᵐ x ∂μ, (∑ i, e i x) ≤
      (Fintype.card I : ℝ) * A * (∑ j, w j x * e j x) +
        B * ∑ i, ∑ j, Q i j x := by
    filter_upwards [hw, hsum, hQ, hcomparison] with x hwx hsx hQx hcx
    exact weighted_overlap_transfer (fun j => w j x) (fun j => e j x)
      (fun i j => Q i j x) hwx hsx hQx hB hcx
  have h := integral_mono_ae hsumE
    ((hsumWE.const_mul ((Fintype.card I : ℝ) * A)).add (hsumQ.const_mul B)) hpoint
  simpa only [Pi.add_apply, integral_add (hsumWE.const_mul ((Fintype.card I : ℝ) * A))
    (hsumQ.const_mul B), integral_const_mul,
    integral_finsetSum _ (fun i _ => he i),
    integral_finsetSum _ (fun j _ => hwe j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hQi i j)),
    integral_finsetSum _ (fun j _ => hQi _ j)] using h

end YangMillsUniqueness.Comparison
