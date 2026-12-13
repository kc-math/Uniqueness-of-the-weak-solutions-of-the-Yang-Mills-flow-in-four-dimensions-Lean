import YangMillsUniqueness.Spatial.ThirdSobolevProductDataLp

/-!
# A faithful bounded inclusion from actual Linfinity on finite measure

Holder multiplication by the actual scalar constant one constructs the
Lp inclusion and its quantitative norm bound. The original function is
retained almost everywhere, so this is not a new representative premise.
-/

namespace YangMillsUniqueness.FiniteMeasureTop
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]

def lower : Lp V ∞ μ →L[ℝ] Lp V p μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ p ∞ p (Lp.const p μ (1 : ℝ))

theorem lower_ae (q : Lp V ∞ μ) : lower μ p q =ᵐ[μ] q := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder
    (r := p) (Lp.const p μ (1 : ℝ)) q
  change lower μ p q =ᵐ[μ] _ at h
  filter_upwards [h,Lp.coeFn_const p μ (1 : ℝ)] with x hx hc
  simpa only [ContinuousLinearMap.lsmul_apply,hc,Function.const_apply,one_smul] using hx

theorem lower_injective : Function.Injective (lower (V := V) μ p) := by
  intro q v he
  apply Lp.ext
  filter_upwards [lower_ae μ p q,lower_ae μ p v] with x hq hv
  rw [he] at hq
  exact hq.symm.trans hv

theorem norm_lower_le (q : Lp V ∞ μ) : ‖lower μ p q‖≤‖Lp.const p μ (1 : ℝ)‖*‖q‖ := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).norm_holder_apply_apply_le
    (r := p) (Lp.const p μ (1 : ℝ)) q
  exact h.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := V))
        (norm_nonneg (Lp.const p μ (1 : ℝ)))) (norm_nonneg q))

end
end YangMillsUniqueness.FiniteMeasureTop
