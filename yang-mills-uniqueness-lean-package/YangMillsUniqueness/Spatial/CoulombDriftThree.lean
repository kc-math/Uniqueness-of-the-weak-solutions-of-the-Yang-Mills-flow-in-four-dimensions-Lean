import YangMillsUniqueness.Spatial.CoulombDriftCompatibility

/-!
# Critical Coulomb drift at exponent three

The actual commutator contraction maps L4 coefficients and L12 gradients
to L3 forcing. Its integral vanishes for the gradient of the same genuine
H1 potential, by the proved full normal Coulomb test. This is a product
and compatibility theorem, not an L3 elliptic regularity theorem.
-/

namespace YangMillsUniqueness.Spatial.CoulombDriftThree
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 12 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
variable {rank : ℕ}

section Holder
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def contraction : Lp (CoefficientFiber rank) 4 μ →L[ℝ]
    Lp (CoefficientFiber rank) 12 μ →L[ℝ] Lp (MatrixFiber rank) 3 μ :=
  (CoulombDriftCompatibility.contractionBilin (rank := rank)).holderL μ 4 12 3

theorem contraction_ae (a : Lp (CoefficientFiber rank) 4 μ)
    (D : Lp (CoefficientFiber rank) 12 μ) :
    contraction μ a D =ᵐ[μ] fun x => CoulombDriftCompatibility.pointwise (a x) (D x) :=
  (CoulombDriftCompatibility.contractionBilin (rank := rank)).coeFn_holder (r := 3) a D

theorem norm_contraction_le (a : Lp (CoefficientFiber rank) 4 μ)
    (D : Lp (CoefficientFiber rank) 12 μ) :
    ‖contraction μ a D‖ ≤ 2*‖a‖*‖D‖ :=
  ((CoulombDriftCompatibility.contractionBilin (rank := rank)).norm_holder_apply_apply_le
    (r := 3) a D).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      CoulombDriftCompatibility.norm_contractionBilin_le (norm_nonneg a)) (norm_nonneg D))

end Holder

theorem integral_contraction_eq_zero (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (D12 : Lp (CoefficientFiber rank) 12 (domainMeasure U))
    (u : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D2 : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hu : WeakGradient U u D2)
    (hD : D12 =ᵐ[domainMeasure U] D2)
    (ha : WeakNormalCoulomb U a) :
    (∫ x, contraction (domainMeasure U) a D12 x ∂domainMeasure U) = 0 := by
  have h4 : MemLp D12 4 (domainMeasure U) :=
    (Lp.memLp D12).mono_exponent (by norm_num)
  let D4 : Lp (CoefficientFiber rank) 4 (domainMeasure U) := h4.toLp D12
  have hD4 : D4 =ᵐ[domainMeasure U] D12 := h4.coeFn_toLp
  have he : contraction (domainMeasure U) a D12 =ᵐ[domainMeasure U]
      CoulombDriftCompatibility.contraction (domainMeasure U) a D4 := by
    filter_upwards [contraction_ae (domainMeasure U) a D12,
      CoulombDriftCompatibility.contraction_ae (domainMeasure U) a D4, hD4] with x hx hy hz
    rw [hx,hy,hz]
  rw [integral_congr_ae he]
  exact CoulombDriftCompatibility.integral_contraction_eq_zero U a D4 u D2 hu (hD4.trans hD) ha

end
end YangMillsUniqueness.Spatial.CoulombDriftThree
