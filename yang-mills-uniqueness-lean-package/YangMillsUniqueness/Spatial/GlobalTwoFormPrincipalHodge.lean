import YangMillsUniqueness.Spatial.TwoFormCriticalHodge
import YangMillsUniqueness.Geometry.TwoFormPrincipalPerturbation

/-! The proved quantitative principal-coefficient perturbation estimate
for genuine global H1 two-forms. The required sharp Hodge equality is
derived from the SAME actual values and weak derivatives. -/

namespace YangMillsUniqueness.Spatial.GlobalTwoFormPrincipalHodge
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalH1TwoFormHodge TwoFormHodgeAlgebra TwoFormPrincipalPerturbation
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (F : Values rank) (D : Gradients rank)
    (hw : ∀ i j,WeakGradient univ (F i j) (D i j)) (hF : ∀ i j,F i j=-(F j i))
    (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 →
      Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ] Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    {δ : ℝ} (hδ : 0≤δ) (hE : ∀ i k j l,‖E i k j l‖≤δ) (hsmall : 1024*δ^2≤(1/2 : ℝ))

include F hw hF hδ hE hsmall in
theorem energy_le : gradientEnergy (derivative D)≤
    (2/3 : ℝ)*cyclicEnergy (derivative D)+8*principalEnergy E (derivative D) := by
  apply hodge_le E (derivative D) hδ hE hsmall
  exact GlobalH1TwoFormHodge.energy_eq F D hw hF

include hF hδ hE hsmall in
theorem criticalEnergy_le :
    (∑ i : Fin 4,∑ j : Fin 4,‖TwoFormCriticalHodge.four F D hw i j‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*
        ((2/3 : ℝ)*cyclicEnergy (derivative D)+8*principalEnergy E (derivative D)) :=
  (TwoFormCriticalHodge.criticalEnergy_le_gradient F D hw).trans
    (mul_le_mul_of_nonneg_left (energy_le F D hw hF E hδ hE hsmall) (sq_nonneg _))

end
end YangMillsUniqueness.Spatial.GlobalTwoFormPrincipalHodge
