import YangMillsUniqueness.Spatial.ThirdSobolevBounded
import YangMillsUniqueness.Geometry.MatrixAlgebra

/-!
# Genuine Holder products used by the W2,3 multiplication data

The matrix products are actual Holder continuous bilinear maps. The
finite-measure L12-to-L6 map is multiplication by the literal constant
one. All representatives and estimates are proved here.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevProductDataLp
noncomputable section
open MeasureTheory Geometry Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (12 : ℝ≥0∞) 12 6 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {rank : ℕ}

def mulLp (p q s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ s)]
    [ENNReal.HolderTriple p q s] :
    Lp (MatrixFiber rank) p μ →L[ℝ] Lp (MatrixFiber rank) q μ →L[ℝ] Lp (MatrixFiber rank) s μ :=
  (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).holderL μ p q s

theorem mulLp_ae (p q s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ s)]
    [ENNReal.HolderTriple p q s]
    (u : Lp (MatrixFiber rank) p μ) (v : Lp (MatrixFiber rank) q μ) :
    mulLp μ p q s u v =ᵐ[μ] fun x => u x*v x :=
  (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).coeFn_holder (r := s) u v

theorem norm_mulLp_le (p q s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ s)]
    [ENNReal.HolderTriple p q s]
    (u : Lp (MatrixFiber rank) p μ) (v : Lp (MatrixFiber rank) q μ) :
    ‖mulLp μ p q s u v‖ ≤ ‖u‖*‖v‖ := by
  apply ((ContinuousLinearMap.mul ℝ (MatrixFiber rank)).norm_holder_apply_apply_le (r := s) u v).trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := MatrixFiber rank))
      (norm_nonneg u)) (norm_nonneg v)

variable [IsFiniteMeasure μ]

def lowerSix : Lp (MatrixFiber rank) 12 μ →L[ℝ] Lp (MatrixFiber rank) 6 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ 12 12 6 (Lp.const 12 μ (1 : ℝ))

theorem lowerSix_ae (u : Lp (MatrixFiber rank) 12 μ) : lowerSix μ u =ᵐ[μ] u := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := MatrixFiber rank)).coeFn_holder (r := 6)
    (Lp.const 12 μ (1 : ℝ)) u
  change lowerSix μ u =ᵐ[μ] _ at h
  filter_upwards [h,Lp.coeFn_const 12 μ (1 : ℝ)] with x hx hc
  simpa only [ContinuousLinearMap.lsmul_apply,hc,Function.const_apply,one_smul] using hx

theorem norm_lowerSix_le (u : Lp (MatrixFiber rank) 12 μ) :
    ‖lowerSix μ u‖ ≤ ‖Lp.const 12 μ (1 : ℝ)‖*‖u‖ := by
  apply ((ContinuousLinearMap.lsmul ℝ ℝ (E := MatrixFiber rank)).norm_holder_apply_apply_le
    (r := 6) (Lp.const 12 μ (1 : ℝ)) u).trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := MatrixFiber rank))
      (norm_nonneg (Lp.const 12 μ (1 : ℝ)))) (norm_nonneg u)

end
end YangMillsUniqueness.Spatial.ThirdSobolevProductDataLp
