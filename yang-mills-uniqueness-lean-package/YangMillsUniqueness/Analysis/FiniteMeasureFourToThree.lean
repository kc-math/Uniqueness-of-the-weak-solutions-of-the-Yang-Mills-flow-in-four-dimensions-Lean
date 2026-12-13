import YangMillsUniqueness.Analysis.FiniteMeasureLp

/-!
# The faithful continuous inclusion of L4 in L3 on finite measure spaces

Holder multiplication by the actual constant one in L12 constructs the
lower-exponent map. Its representative is the same field almost everywhere.
-/

namespace YangMillsUniqueness.FiniteMeasureFourToThree
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (12 : ℝ≥0∞) 4 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Ω) [IsFiniteMeasure μ]

def lower : Lp V 4 μ →L[ℝ] Lp V 3 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ 12 4 3 (Lp.const 12 μ (1 : ℝ))

theorem lower_ae (q : Lp V 4 μ) : lower μ q =ᵐ[μ] q := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder (r := 3)
    (Lp.const 12 μ (1 : ℝ)) q
  change lower μ q =ᵐ[μ] _ at h
  filter_upwards [h, Lp.coeFn_const 12 μ (1 : ℝ)] with x hx hc
  simpa only [ContinuousLinearMap.lsmul_apply, hc, Function.const_apply, one_smul] using hx

theorem lower_injective : Function.Injective (lower (V := V) μ) := by
  intro u v he
  apply Lp.ext
  filter_upwards [lower_ae μ u, lower_ae μ v] with x hu hv
  rw [he] at hu
  exact hu.symm.trans hv

theorem norm_lower_le (q : Lp V 4 μ) :
    ‖lower μ q‖ ≤ ‖Lp.const 12 μ (1 : ℝ)‖*‖q‖ := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).norm_holder_apply_apply_le
    (r := 3) (Lp.const 12 μ (1 : ℝ)) q
  exact h.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := V))
        (norm_nonneg (Lp.const 12 μ (1 : ℝ)))) (norm_nonneg q))

theorem norm_lower_operator_le : ‖lower (V := V) μ‖ ≤ ‖Lp.const 12 μ (1 : ℝ)‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_lower_le μ)

end
end YangMillsUniqueness.FiniteMeasureFourToThree
