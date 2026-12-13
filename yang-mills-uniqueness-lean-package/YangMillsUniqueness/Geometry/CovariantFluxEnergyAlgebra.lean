import YangMillsUniqueness.Geometry.MetricFluxAlgebra

/-! The exact finite contraction sign behind curvature dissipation.
Antisymmetry of the actual flux derivative gives NEGATIVE twice its
divergence pairing. No spatial integration or PDE identity is assumed
by this finite algebra lemma. -/
namespace YangMillsUniqueness.Geometry.CovariantFluxEnergyAlgebra
noncomputable section
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {J W : Type*} [Fintype J] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def divergence (C : J → J → J → W) (l : J) : W := ∑ j,C j l j

theorem curl_pairing (X : J → W) (C : J → J → J → W)
    (hC : ∀ i j k,C i j k= -C j i k) :
    (∑ i,∑ j,(inner ℝ (X i) (C i j j)-inner ℝ (X j) (C i j i)))=
      -2*∑ l,inner ℝ (X l) (divergence C l) := by
  have hA : (∑ i,∑ j,inner ℝ (X i) (C i j j))= -(∑ l,inner ℝ (X l) (divergence C l)) := by
    simp only [divergence,inner_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hC i j j,inner_neg_right]
  have hB : (∑ i,∑ j,inner ℝ (X j) (C i j i))=∑ l,inner ℝ (X l) (divergence C l) := by
    simp only [divergence,inner_sum]
    exact Finset.sum_comm
  simp only [Finset.sum_sub_distrib]
  rw [hA,hB]
  ring

theorem cutoff_curl_pairing (X : J → W) (H : J → J → W) (C : J → J → J → W)
    (hH : ∀ i j,H i j= -H j i) (hC : ∀ i j m,C i j m= -C j i m) (c : ℝ) (dc : J → ℝ) :
    (∑ i,∑ j,(inner ℝ (X i) ((2*c*dc j) • H i j+c^2 • C i j j)-
      inner ℝ (X j) ((2*c*dc i) • H i j+c^2 • C i j i)))=
      -2*c^2*(∑ l,inner ℝ (X l) (divergence C l))-
        4*c*(∑ l,∑ j,dc j*inner ℝ (X l) (H j l)) := by
  let K := fun i j m => (2*c*dc m) • H i j+c^2 • C i j m
  have hK : ∀ i j m,K i j m= -K j i m := by
    intro i j m
    dsimp only [K]
    rw [hH i j,hC i j m,smul_neg,smul_neg,neg_add]
  have he := curl_pairing X K hK
  have hd : (∑ l,inner ℝ (X l) (divergence K l))=
      (2*c)*(∑ l,∑ j,dc j*inner ℝ (X l) (H j l))+c^2*(∑ l,inner ℝ (X l) (divergence C l)) := by
    simp only [K,divergence,inner_sum,inner_add_right,real_inner_smul_right,
      Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  change _= -2*(∑ l,inner ℝ (X l) (divergence K l)) at he
  rw [hd] at he
  exact he.trans (by ring)

end
end YangMillsUniqueness.Geometry.CovariantFluxEnergyAlgebra
