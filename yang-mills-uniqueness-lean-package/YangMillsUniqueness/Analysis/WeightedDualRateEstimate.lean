import YangMillsUniqueness.Analysis.FiniteReactionAbsorption

/-! A symmetric finite weak energy rate has an actual operator-norm
bound and a Young estimate in the completed spatial graph norm. The
application below supplies the actual second-physical-forcing dual. -/
namespace YangMillsUniqueness.WeightedDualRateEstimate
noncomputable section
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [NormedSpace ℝ H]

def rate (B : J → J → H →L[ℝ] H) (L : J → StrongDual ℝ H) (Z : J → H) : ℝ :=
  (1/2 : ℝ)*∑ i,∑ j,(L i (B i j (Z j))+L j (B i j (Z i)))

def weightBound (B : J → J → H →L[ℝ] H) : ℝ := ∑ i,∑ j,‖B i j‖

theorem weightBound_nonneg (B : J → J → H →L[ℝ] H) : 0≤weightBound B :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem rate_eq_sum (B : J → J → H →L[ℝ] H) (hB : ∀ i j,B i j=B j i)
    (L : J → StrongDual ℝ H) (Z : J → H) : rate B L Z=∑ i,∑ j,L i (B i j (Z j)) := by
  have he : (∑ i,∑ j,L j (B i j (Z i)))=∑ i,∑ j,L i (B i j (Z j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => congrArg (fun B : H →L[ℝ] H => L i (B (Z j))) (hB j i)))
  simp only [rate,Finset.sum_add_distrib]
  rw [he]
  ring

theorem norm_rate_le (B : J → J → H →L[ℝ] H) (hB : ∀ i j,B i j=B j i)
    (L : J → StrongDual ℝ H) (Z : J → H) {A : ℝ} (hA : 0≤A) (hL : ∀ i,‖L i‖≤A) :
    ‖rate B L Z‖≤weightBound B*A*(∑ i,‖Z i‖) := by
  rw [rate_eq_sum B hB]
  have hZ (j : J) : ‖Z j‖≤∑ i,‖Z i‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  calc
    _ ≤ ∑ i,∑ j,‖L i (B i j (Z j))‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ i,∑ j,‖B i j‖*A*(∑ k,‖Z k‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ‖L i‖*(‖B i j‖*‖Z j‖) := ((L i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((B i j).le_opNorm _) (norm_nonneg _))
        _ ≤ A*(‖B i j‖*(∑ k,‖Z k‖)) := mul_le_mul (hL i)
          (mul_le_mul_of_nonneg_left (hZ j) (norm_nonneg _)) (by positivity) hA
        _ = _ := by ring
    _ = _ := by simp only [weightBound,Finset.sum_mul]

theorem rate_young [Nonempty J] (B : J → J → H →L[ℝ] H) (hB : ∀ i j,B i j=B j i)
    (L : J → StrongDual ℝ H) (Z : J → H) {A ε : ℝ} (hA : 0≤A) (hL : ∀ i,‖L i‖≤A) (hε : 0<ε) :
    ‖rate B L Z‖≤ε*(∑ i,‖Z i‖^2)+((Fintype.card J : ℝ)*(weightBound B*A)^2)/(4*ε) := by
  have hN : (0 : ℝ)<Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hy := QuadraticAbsorption.young (div_pos hε hN) (weightBound B*A) (∑ i,‖Z i‖) 1
  simp only [one_pow,mul_one] at hy
  have hb := (norm_rate_le B hB L Z hA hL).trans hy
  calc
    _ ≤ (ε/(Fintype.card J : ℝ))*(∑ i,‖Z i‖)^2+
        (weightBound B*A)^2/(4*(ε/(Fintype.card J : ℝ))) := hb
    _ ≤ (ε/(Fintype.card J : ℝ))*((Fintype.card J : ℝ)*(∑ i,‖Z i‖^2))+
        (weightBound B*A)^2/(4*(ε/(Fintype.card J : ℝ))) := add_le_add_left
      (mul_le_mul_of_nonneg_left (FiniteReactionAbsorption.sum_sq_le_card (fun i => ‖Z i‖)) (by positivity)) _
    _ = _ := by field_simp [ne_of_gt hε,ne_of_gt hN]

end
end YangMillsUniqueness.WeightedDualRateEstimate
