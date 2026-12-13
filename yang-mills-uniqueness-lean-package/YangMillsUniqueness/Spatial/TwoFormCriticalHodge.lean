import YangMillsUniqueness.Spatial.GlobalH1TwoFormHodge
import YangMillsUniqueness.Spatial.GlobalSobolevCritical

/-! Genuine critical L4 representatives of the same global weak two-form,
with their quantitative bound by the exact Hodge energies. The embedding
constant is the already proved four-dimensional Sobolev constant. -/

namespace YangMillsUniqueness.Spatial.TwoFormCriticalHodge
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalH1TwoFormHodge TwoFormHodgeAlgebra
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (F : Values rank) (D : Gradients rank)
    (hw : ∀ i j,WeakGradient univ (F i j) (D i j))

def four (i j : Fin 4) : Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  GlobalSobolevCritical.four (GlobalSobolevGraph.ofWeakGradient (F i j) (D i j) (hw i j))

theorem four_ae (i j : Fin 4) : four F D hw i j =ᵐ[volume] F i j :=
  GlobalSobolevCritical.four_ae _

theorem norm_four_le (i j : Fin 4) : ‖four F D hw i j‖≤(SmoothBallSobolev.smoothConstant : ℝ)*‖D i j‖ :=
  GlobalSobolevCritical.norm_four_le_gradient _

theorem criticalEnergy_le_gradient :
    (∑ i : Fin 4,∑ j : Fin 4,‖four F D hw i j‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*gradientEnergy (derivative D) := by
  rw [gradientEnergy_eq]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ ((SmoothBallSobolev.smoothConstant : ℝ)*‖D i j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_four_le F D hw i j) 2
    _ = _ := mul_pow _ _ _

theorem criticalEnergy_le (hF : ∀ i j,F i j=-(F j i)) :
    (∑ i : Fin 4,∑ j : Fin 4,‖four F D hw i j‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*
        ((1/3 : ℝ)*cyclicEnergy (derivative D)+2*divergenceEnergy D) := by
  have h := criticalEnergy_le_gradient F D hw
  rwa [GlobalH1TwoFormHodge.energy_eq F D hw hF] at h

end
end YangMillsUniqueness.Spatial.TwoFormCriticalHodge
