import YangMillsUniqueness.Analysis.FiniteMeasureLp

/-!
# Faithful continuous lowering from L3 to L2

On an actual finite measure space Holder multiplication by the constant
one in L6 gives a continuous linear inclusion. Its representative is the
same field almost everywhere. This transports distributional graphs,
not any elliptic regularity assertion.
-/

namespace YangMillsUniqueness.FiniteMeasureThree
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (6 : ℝ≥0∞) 3 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Ω) [IsFiniteMeasure μ]

def lower : Lp V 3 μ →L[ℝ] Lp V 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ 6 3 2 (Lp.const 6 μ (1 : ℝ))

theorem lower_ae (q : Lp V 3 μ) : lower μ q =ᵐ[μ] q := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder (r := 2)
    (Lp.const 6 μ (1 : ℝ)) q
  change lower μ q =ᵐ[μ] _ at h
  filter_upwards [h, Lp.coeFn_const 6 μ (1 : ℝ)] with x hx hc
  simpa only [ContinuousLinearMap.lsmul_apply, hc, Function.const_apply, one_smul] using hx

theorem lower_injective : Function.Injective (lower (V := V) μ) := by
  intro u v he
  apply Lp.ext
  filter_upwards [lower_ae μ u, lower_ae μ v] with x hu hv
  rw [he] at hu
  exact hu.symm.trans hv

theorem norm_lower_le (q : Lp V 3 μ) :
    ‖lower μ q‖ ≤ ‖Lp.const 6 μ (1 : ℝ)‖*‖q‖ := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).norm_holder_apply_apply_le
    (r := 2) (Lp.const 6 μ (1 : ℝ)) q
  exact h.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := V))
        (norm_nonneg (Lp.const 6 μ (1 : ℝ)))) (norm_nonneg q))

end
end YangMillsUniqueness.FiniteMeasureThree
