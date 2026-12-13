import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Concrete lower-exponent maps on finite measure spaces

Multiplication by the actual constant-one class constructs the bounded
L2-to-L1 and L4-to-L2 maps. Their representatives agree almost everywhere
with the original field, so strong limits can be transported without
introducing a separate identification hypothesis.
-/

namespace YangMillsUniqueness.FiniteMeasureLp

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
  rw [show (4 : ℝ≥0∞) = 2*2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ∞)), ← add_mul,
    ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Ω) [IsFiniteMeasure μ]

def twoToOne : Lp V 2 μ →L[ℝ] Lp V 1 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ 2 2 1 (Lp.const 2 μ (1 : ℝ))

theorem twoToOne_ae (q : Lp V 2 μ) : twoToOne μ q =ᵐ[μ] q := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder (r := 1) (Lp.const 2 μ (1 : ℝ)) q
  change twoToOne μ q =ᵐ[μ] _ at h
  filter_upwards [h, Lp.coeFn_const 2 μ (1 : ℝ)] with x hx hc
  simpa only [ContinuousLinearMap.lsmul_apply, hc, Function.const_apply, one_smul] using hx

def fourToTwo : Lp V 4 μ →L[ℝ] Lp V 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ 4 4 2 (Lp.const 4 μ (1 : ℝ))

theorem fourToTwo_ae (q : Lp V 4 μ) : fourToTwo μ q =ᵐ[μ] q := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder (r := 2) (Lp.const 4 μ (1 : ℝ)) q
  change fourToTwo μ q =ᵐ[μ] _ at h
  filter_upwards [h, Lp.coeFn_const 4 μ (1 : ℝ)] with x hx hc
  simpa only [ContinuousLinearMap.lsmul_apply, hc, Function.const_apply, one_smul] using hx

end
end YangMillsUniqueness.FiniteMeasureLp
