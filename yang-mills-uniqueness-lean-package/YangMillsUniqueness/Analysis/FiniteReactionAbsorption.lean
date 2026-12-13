import YangMillsUniqueness.Analysis.QuadraticAbsorption
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite cross-component reaction estimates combine into ONE Young
estimate. Cauchy--Schwarz supplies the exact finite-cardinality factor;
no energy comparison or integrability is supplied as a conclusion premise. -/
namespace YangMillsUniqueness.FiniteReactionAbsorption
noncomputable section
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {J : Type*} [Fintype J]

theorem sum_sq_le_card (f : J → ℝ) : (∑ i,f i)^2≤(Fintype.card J : ℝ)*∑ i,f i^2 := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1 : ℝ)) f
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using he

theorem norm_sum_le_product (R : J → J → ℝ) (K Y : J → ℝ) (A : ℝ)
    (hR : ∀ i j,‖R i j‖≤A*K i*Y j) :
    ‖∑ i,∑ j,R i j‖≤A*(∑ i,K i)*(∑ j,Y j) := by
  calc
    _ ≤ ∑ i,∑ j,‖R i j‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ i,∑ j,A*K i*Y j := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hR i j))
    _ = ∑ i,(A*K i)*(∑ j,Y j) := Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum]

theorem reaction_young (R : J → J → ℝ) (K Y : J → ℝ) (W C S D : ℝ)
    (hW : 0≤W) (hK : ∀ i,0≤K i) (hY : ∀ i,0≤Y i)
    (hR : ∀ i j,‖R i j‖≤2*W*K i*S*Y j) (hS : S≤C*D)
    {ε : ℝ} (hε : 0<ε) :
    ‖∑ i,∑ j,R i j‖≤ε*D^2+
      (((Fintype.card J : ℝ)^2*(W*C)^2)/ε)*(∑ i,K i^2)*(∑ j,Y j^2) := by
  let k := ∑ i,K i
  let y := ∑ i,Y i
  have hk : 0≤k := Finset.sum_nonneg (fun i _ => hK i)
  have hy : 0≤y := Finset.sum_nonneg (fun i _ => hY i)
  have hsum := norm_sum_le_product R K Y (2*W*S) (fun i j => (hR i j).trans_eq (by ring))
  have hb : ‖∑ i,∑ j,R i j‖≤(2*W*C*k)*D*y := by
    apply hsum.trans
    change (2*W*S)*k*y≤_
    calc
      _ = (2*W*k)*S*y := by ring
      _ ≤ (2*W*k)*(C*D)*y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS (by positivity)) hy
      _ = _ := by ring
  have hk₂ := sum_sq_le_card K
  have hy₂ := sum_sq_le_card Y
  have hprod : k^2*y^2≤((Fintype.card J : ℝ)*(∑ i,K i^2))*
      ((Fintype.card J : ℝ)*(∑ i,Y i^2)) :=
    mul_le_mul hk₂ hy₂ (sq_nonneg _) (by positivity)
  calc
    _ ≤ ε*D^2+((2*W*C*k)^2/(4*ε))*y^2 := hb.trans (QuadraticAbsorption.young hε _ _ _)
    _ = ε*D^2+((W*C)^2/ε)*(k^2*y^2) := by field_simp [ne_of_gt hε];ring
    _ ≤ ε*D^2+((W*C)^2/ε)*(((Fintype.card J : ℝ)*(∑ i,K i^2))*
        ((Fintype.card J : ℝ)*(∑ i,Y i^2))) := add_le_add_right
      (mul_le_mul_of_nonneg_left hprod (by positivity)) _
    _ = _ := by ring

end
end YangMillsUniqueness.FiniteReactionAbsorption
