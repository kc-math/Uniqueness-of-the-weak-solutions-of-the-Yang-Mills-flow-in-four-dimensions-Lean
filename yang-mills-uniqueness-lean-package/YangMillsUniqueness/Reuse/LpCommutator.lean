/- Adapted from the existing ApproxYangMills project, snapshot 2026-11-10.
See REUSE_PROVENANCE.json for exact source hashes and extraction scope. -/
import YangMillsUniqueness.Reuse.RealCommutator
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.Holder

/-!
# The actual coefficient commutator on Lebesgue spaces

The finite-array commutator is a concrete bounded bilinear map with norm
at most two. Mathlib's proved Holder inequality lifts it to actual Lp
spaces. All almost-everywhere identifications with the original ring
commutator are proved. No spatial convergence of the finite flows is
assumed or asserted, and no alternative scalar or Hilbert norm is put on
the coefficient arrays.
-/

namespace YangMillsUniqueness.Reuse

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LpCommutator

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 600000

variable {I V : Type*} [Fintype I] [NormedRing V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- Norm estimate extracted from `FlowDifferenceEstimate.lean`. -/
theorem norm_commutator_le (a b : V) : ‖⁅a, b⁆‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  rw [Ring.lie_def]
  have h := (norm_sub_le (a * b) (b * a)).trans (add_le_add (norm_mul_le a b) (norm_mul_le b a))
  nlinarith

private def arrayBracketLinear : (I → V) →ₗ[ℝ] (I → V) →ₗ[ℝ] (I → I → V) :=
  LinearMap.mk₂ ℝ (fun a b i j => realCommutator (a i) (b j))
    (by intro a b c; ext i j; simp only [Pi.add_apply, map_add, add_apply])
    (by intro r a b; ext i j; simp only [Pi.smul_apply, map_smul, smul_apply])
    (by intro a b c; ext i j; simp only [Pi.add_apply, map_add])
    (by intro r a b; ext i j; simp only [Pi.smul_apply, map_smul])

private theorem arrayBracketLinear_bound (a b : I → V) :
    ‖arrayBracketLinear a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  exact (norm_commutator_le (a i) (b j)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (by norm_num))
      (norm_le_pi_norm b j) (norm_nonneg _) (by positivity))

/-- The actual array `(i,j) ↦ [a_i,b_j]` as a bounded real bilinear map. -/
def arrayBracket : (I → V) →L[ℝ] (I → V) →L[ℝ] (I → I → V) :=
  (arrayBracketLinear (I := I) (V := V)).mkContinuous₂ 2
    (arrayBracketLinear_bound (I := I) (V := V))

@[simp] theorem arrayBracket_apply (a b : I → V) (i j : I) :
    arrayBracket (I := I) (V := V) a b i j = ⁅a i, b j⁆ := rfl

theorem norm_arrayBracket_le : ‖arrayBracket (I := I) (V := V)‖ ≤ 2 :=
  (arrayBracketLinear (I := I) (V := V)).mkContinuous₂_norm_le (by norm_num)
    (arrayBracketLinear_bound (I := I) (V := V))

/-- The exponent relation for `L^(2p) × L^(2p) → L^p` is proved,
including the extended endpoints. -/
theorem holderTriple_double (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p where
  inv_add_inv_eq_inv := by
    rw [ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ∞)), ← add_mul]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p q r : ℝ≥0∞) [ENNReal.HolderTriple p q r]

/-- Integrability of actual bracket coefficients follows from Holder. -/
theorem memLp_arrayBracket {a b : X → I → V} (ha : MemLp a p μ) (hb : MemLp b q μ) :
    MemLp (fun x i j => ⁅a x i, b x j⁆) r μ :=
  (arrayBracket (I := I) (V := V)).memLp_of_bilin r ha hb

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- A genuine bounded bilinear operator on Lebesgue equivalence classes. -/
def bracket : Lp (I → V) p μ →L[ℝ] Lp (I → V) q μ →L[ℝ] Lp (I → I → V) r μ :=
  (arrayBracket (I := I) (V := V)).holderL μ p q r

theorem coeFn_bracket (a : Lp (I → V) p μ) (b : Lp (I → V) q μ) :
    bracket (I := I) (V := V) μ p q r a b =ᵐ[μ] fun x i j => ⁅a x i, b x j⁆ :=
  (arrayBracket (I := I) (V := V)).coeFn_holder a b

theorem norm_bracket_le : ‖bracket (I := I) (V := V) μ p q r‖ ≤ 2 :=
  ((arrayBracket (I := I) (V := V)).norm_holderL_le
    (μ := μ) (p := p) (q := q) (r := r)).trans norm_arrayBracket_le

theorem norm_bracket_apply_le (a : Lp (I → V) p μ) (b : Lp (I → V) q μ) :
    ‖bracket (I := I) (V := V) μ p q r a b‖ ≤ 2 * ‖a‖ * ‖b‖ :=
  ((arrayBracket (I := I) (V := V)).norm_holder_apply_apply_le (r := r) a b).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_arrayBracket_le (I := I) (V := V))
        (norm_nonneg a)) (norm_nonneg b))

/-- Quantitative stability of the actual bracket in the output Lp norm. -/
theorem norm_bracket_sub_le (a a₀ : Lp (I → V) p μ) (b b₀ : Lp (I → V) q μ) :
    ‖bracket (I := I) (V := V) μ p q r a b - bracket (I := I) (V := V) μ p q r a₀ b₀‖ ≤
      2 * ‖a - a₀‖ * ‖b‖ + 2 * ‖a₀‖ * ‖b - b₀‖ := by
  have he : bracket (I := I) (V := V) μ p q r a b - bracket (I := I) (V := V) μ p q r a₀ b₀ =
      bracket (I := I) (V := V) μ p q r (a - a₀) b + bracket (I := I) (V := V) μ p q r a₀ (b - b₀) := by
    simp only [map_sub, sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_bracket_apply_le μ p q r _ _) (norm_bracket_apply_le μ p q r _ _))


end LpCommutator

end

end YangMillsUniqueness.Reuse
