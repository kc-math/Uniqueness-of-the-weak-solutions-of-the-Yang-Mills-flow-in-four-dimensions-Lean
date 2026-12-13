import YangMillsUniqueness.Spatial.GlobalSmoothTwoFormFlux
import YangMillsUniqueness.Spatial.CompactTwoFormDifference
import YangMillsUniqueness.Analysis.FiniteReactionAbsorption

/-! The differentiated metric lower term is bounded by the SAME actual
curvature value. Its constant is constructed from genuine coefficient
derivative bounds. Compact differences keep the native value norm. -/
namespace YangMillsUniqueness.Spatial.SmoothTwoFormLowerBound
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment GlobalH1TwoFormHodge
open scoped ENNReal Topology BigOperators ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
private theorem entry_le_sum {J : Type*} [Fintype J] (f : J → ℝ) (hf : ∀ j,0≤f j) (j : J) :
    f j≤∑ k,f k := Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)
variable {rank : ℕ} (B : GlobalSmoothTwoFormFlux.Coefficients)
abbrev Pair := Fin 4×Fin 4
abbrev Index := (Fin 4×Fin 4)×Pair

def coefficientBound : ℝ := ∑ z : Index,((B z.2.1 z.2.2 z.1.1 z.1.2).derivative z.1.1).bound

theorem coefficientBound_nonneg : 0≤coefficientBound B := Finset.sum_nonneg (fun z _ =>
  ((B z.2.1 z.2.2 z.1.1 z.1.2).derivative z.1.1).nonneg)

theorem derivative_le_bound (i k j l : Fin 4) : ((B i k j l).derivative j).bound≤coefficientBound B :=
  entry_le_sum (fun z : Index => ((B z.2.1 z.2.2 z.1.1 z.1.2).derivative z.1.1).bound)
    (fun z => ((B z.2.1 z.2.2 z.1.1 z.1.2).derivative z.1.1).nonneg) (((j,l),(i,k)) : Index)

def constant : ℝ := 1024*(coefficientBound B)^2

theorem constant_nonneg : 0≤constant B := by unfold constant;positivity

theorem norm_lower_le (F : Values rank) (l : Fin 4) :
    ‖GlobalSmoothTwoFormFlux.lower B F l‖≤4*coefficientBound B*(∑ z : Pair,‖F z.1 z.2‖) := by
  calc
    _ ≤ ∑ j : Fin 4,∑ z : Pair,((B z.1 z.2 j l).derivative j).bound*‖F z.1 z.2‖ :=
      GlobalSmoothTwoFormFlux.lower_norm_le B F l
    _ ≤ ∑ j : Fin 4,∑ z : Pair,coefficientBound B*‖F z.1 z.2‖ :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun z _ =>
        mul_le_mul_of_nonneg_right (derivative_le_bound B z.1 z.2 j l) (norm_nonneg _)))
    _ = _ := by simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring

theorem energy_le (F : Values rank) :
    (∑ l : Fin 4,‖GlobalSmoothTwoFormFlux.lower B F l‖^2)≤constant B*(∑ z : Pair,‖F z.1 z.2‖^2) := by
  have hB := coefficientBound_nonneg B
  have hp (l : Fin 4) : ‖GlobalSmoothTwoFormFlux.lower B F l‖^2≤
      16*(coefficientBound B)^2*(∑ z : Pair,‖F z.1 z.2‖)^2 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_lower_le B F l) 2).trans_eq (by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hp l)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have hCS := FiniteReactionAbsorption.sum_sq_le_card (fun z : Pair => ‖F z.1 z.2‖)
  norm_num only [Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat] at hCS
  calc
    _ ≤ 64*(coefficientBound B)^2*(∑ z : Pair,‖F z.1 z.2‖)^2 := by nlinarith [hs]
    _ ≤ 64*(coefficientBound B)^2*(16*(∑ z : Pair,‖F z.1 z.2‖^2)) :=
      mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = _ := by unfold constant;ring

variable {U : Set Domain} (hU : MeasurableSet U) {χ : Domain → ℝ}
  (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχU : tsupport χ⊆U) (hχbound : ∀ x∈U,‖χ x‖≤1)

theorem compact_difference_energy_le (F H : CompactTwoFormHodge.Values rank U) :
    (∑ l : Fin 4,‖GlobalSmoothTwoFormFlux.lower B
      (fun i k => CompactTwoFormHodge.value hU hχ hχU hχbound F i k-
        CompactTwoFormHodge.value hU hχ hχU hχbound H i k) l‖^2)≤
      constant B*(∑ z : Pair,‖F z.1 z.2-H z.1 z.2‖^2) := by
  apply (energy_le B _).trans
  apply mul_le_mul_of_nonneg_left _ (constant_nonneg B)
  apply Finset.sum_le_sum
  intro z _
  exact pow_le_pow_left₀ (norm_nonneg _)
    (CompactTwoFormDifference.norm_value_difference_le hU hχ hχU hχbound F H z.1 z.2) 2

end
end YangMillsUniqueness.Spatial.SmoothTwoFormLowerBound
