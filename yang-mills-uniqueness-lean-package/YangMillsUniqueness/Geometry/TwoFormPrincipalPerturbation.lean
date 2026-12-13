import YangMillsUniqueness.Geometry.TwoFormHodgeAlgebra

/-! Quantitative absorption for the actual finite two-form principal
contraction. Its coefficient error is measured componentwise in operator
norm. The sharp spatial Hodge equality is used only in the final algebraic
step; the genuine weak-field application supplies it from its proof. -/

namespace YangMillsUniqueness.Geometry.TwoFormPrincipalPerturbation
noncomputable section
open TwoFormHodgeAlgebra
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev Triple := Fin 4 × (Fin 4 × Fin 4)

omit [InnerProductSpace ℝ V] in
theorem norm_sum_sq_le {κ : Type*} [Fintype κ] (f : κ → V) :
    ‖∑ k,f k‖^2≤(Fintype.card κ : ℝ)*(∑ k,‖f k‖^2) := by
  calc
    _ ≤ (∑ k,‖f k‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ => (1 : ℝ)) (fun k => ‖f k‖))

omit [InnerProductSpace ℝ V] in
theorem norm_sub_sq_le (u v : V) : ‖u-v‖^2≤2*‖u‖^2+2*‖v‖^2 := by
  have h : ‖u-v‖^2≤(‖u‖+‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

def ordinaryDiv (D : Fin 4 → Fin 4 → Fin 4 → V) (l : Fin 4) : V := ∑ i : Fin 4,D i l i
def identityCoefficient (i k j l : Fin 4) : ℝ := (if i=j then 1 else 0)*(if k=l then 1 else 0)

theorem identity_contraction (D : Fin 4 → Fin 4 → Fin 4 → V) (l : Fin 4) :
    (∑ i : Fin 4,∑ k : Fin 4,∑ j : Fin 4,identityCoefficient i k j l • D i k j)=ordinaryDiv D l := by
  simp [identityCoefficient,ordinaryDiv,ite_smul]

def error (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V →L[ℝ] V)
    (D : Fin 4 → Fin 4 → Fin 4 → V) (l : Fin 4) : V := ∑ q : Triple,E q.1 q.2.1 q.2.2 l (D q.1 q.2.1 q.2.2)
def principal (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V →L[ℝ] V)
    (D : Fin 4 → Fin 4 → Fin 4 → V) (l : Fin 4) : V := ordinaryDiv D l+error E D l
def ordinaryEnergy (D : Fin 4 → Fin 4 → Fin 4 → V) : ℝ := ∑ l : Fin 4,‖ordinaryDiv D l‖^2
def principalEnergy (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V →L[ℝ] V)
    (D : Fin 4 → Fin 4 → Fin 4 → V) : ℝ := ∑ l : Fin 4,‖principal E D l‖^2

theorem error_sq_le (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V →L[ℝ] V)
    (D : Fin 4 → Fin 4 → Fin 4 → V) {δ : ℝ} (hδ : 0≤δ)
    (hE : ∀ i k j l,‖E i k j l‖≤δ) (l : Fin 4) :
    ‖error E D l‖^2≤64*δ^2*gradientEnergy D := by
  have hb (q : Triple) : ‖E q.1 q.2.1 q.2.2 l (D q.1 q.2.1 q.2.2)‖≤δ*‖D q.1 q.2.1 q.2.2‖ :=
    ((E q.1 q.2.1 q.2.2 l).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hE _ _ _ _) (norm_nonneg _))
  calc
    _ ≤ 64*(∑ q : Triple,‖E q.1 q.2.1 q.2.2 l (D q.1 q.2.1 q.2.2)‖^2) := by
      have hc := norm_sum_sq_le (fun q : Triple => E q.1 q.2.1 q.2.2 l (D q.1 q.2.1 q.2.2))
      norm_num only [Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat] at hc
      exact hc
    _ ≤ 64*(∑ q : Triple,δ^2*‖D q.1 q.2.1 q.2.2‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro q _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mpr (hb q) |>.trans_eq (mul_pow _ _ _)
    _ = _ := by simp only [←Finset.mul_sum,Fintype.sum_prod_type,gradientEnergy,mul_assoc]

theorem error_energy_le (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V →L[ℝ] V)
    (D : Fin 4 → Fin 4 → Fin 4 → V) {δ : ℝ} (hδ : 0≤δ)
    (hE : ∀ i k j l,‖E i k j l‖≤δ) :
    (∑ l : Fin 4,‖error E D l‖^2)≤256*δ^2*gradientEnergy D := by
  calc
    _ ≤ ∑ l : Fin 4,64*δ^2*gradientEnergy D := Finset.sum_le_sum (fun l _ => error_sq_le E D hδ hE l)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem ordinary_energy_le (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V →L[ℝ] V)
    (D : Fin 4 → Fin 4 → Fin 4 → V) {δ : ℝ} (hδ : 0≤δ)
    (hE : ∀ i k j l,‖E i k j l‖≤δ) :
    ordinaryEnergy D≤2*principalEnergy E D+512*δ^2*gradientEnergy D := by
  have h (l : Fin 4) : ‖ordinaryDiv D l‖^2≤2*‖principal E D l‖^2+2*‖error E D l‖^2 := by
    have he : ordinaryDiv D l=principal E D l-error E D l := by simp only [principal,add_sub_cancel_right]
    rw [he]
    exact norm_sub_sq_le _ _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => h l)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have he := error_energy_le E D hδ hE
  change ordinaryEnergy D≤2*principalEnergy E D+2*(∑ l : Fin 4,‖error E D l‖^2) at hs
  linarith

theorem hodge_le (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V →L[ℝ] V)
    (D : Fin 4 → Fin 4 → Fin 4 → V) {δ : ℝ} (hδ : 0≤δ)
    (hE : ∀ i k j l,‖E i k j l‖≤δ) (hsmall : 1024*δ^2≤(1/2 : ℝ))
    (hHodge : gradientEnergy D=(1/3 : ℝ)*cyclicEnergy D+2*ordinaryEnergy D) :
    gradientEnergy D≤(2/3 : ℝ)*cyclicEnergy D+8*principalEnergy E D := by
  have ho := ordinary_energy_le E D hδ hE
  have hnon : 0≤gradientEnergy D := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => sq_nonneg _)))
  have ha := mul_le_mul_of_nonneg_right hsmall hnon
  nlinarith

end
end YangMillsUniqueness.Geometry.TwoFormPrincipalPerturbation
