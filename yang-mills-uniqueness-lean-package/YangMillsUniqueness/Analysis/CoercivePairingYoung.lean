import YangMillsUniqueness.Analysis.QuadraticAbsorption
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A positive actual quadratic energy absorbs any L2 pairing. This
algebraic theorem is later applied with the proved metric one-form
coercivity, not an assumed forcing estimate. -/
namespace YangMillsUniqueness.CoercivePairingYoung
noncomputable section
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_pairing_le {c ε m D : ℝ} (hc : 0<c) (hε : 0<ε) (hm : 0≤m)
    (X Y : H) (hD : c*‖X‖^2≤D) :
    m*‖inner ℝ X Y‖≤ε*D+(m^2/(4*ε*c))*‖Y‖^2 := by
  have hb := QuadraticAbsorption.young (mul_pos hε hc) m ‖X‖ ‖Y‖
  have hscale : (ε*c)*‖X‖^2≤ε*D := by
    nlinarith [mul_le_mul_of_nonneg_left hD hε.le]
  calc
    _ ≤ m*‖X‖*‖Y‖ := (mul_le_mul_of_nonneg_left (norm_inner_le_norm X Y) hm).trans_eq (mul_assoc _ _ _).symm
    _ ≤ (ε*c)*‖X‖^2+(m^2/(4*(ε*c)))*‖Y‖^2 := hb
    _ ≤ ε*D+(m^2/(4*(ε*c)))*‖Y‖^2 := add_le_add_left hscale _
    _ = _ := by ring

end
end YangMillsUniqueness.CoercivePairingYoung
