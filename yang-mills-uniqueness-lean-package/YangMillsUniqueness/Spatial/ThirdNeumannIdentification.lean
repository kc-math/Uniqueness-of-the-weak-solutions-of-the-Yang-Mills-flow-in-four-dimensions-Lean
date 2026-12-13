import YangMillsUniqueness.Spatial.ThirdNeumannOperator

/-!
# Identification and injectivity of the actual W2,3 Neumann operator

Every element of the actual mean-zero zero-normal-trace domain solves the
full H1 variational equation of its literal negative Laplacian. The same
constructed energy inverse therefore identifies its value and gradient.
Actual weak derivative uniqueness then proves injectivity of the strong
operator, including Hessians. Neither surjectivity nor a W2,3 inverse norm
is concluded.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannIdentification
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment ThirdSobolevGraph ThirdNeumannOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

def rawEnergy : Graph rank r →L[ℝ] WeakSobolevClosed.Ambient (rank := rank) (ball (0 : Domain) r) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp
    (valueTwo.prod gradientTwo)

def energy (hr : 0 < r) : ThirdNeumannOperator.Space rank hr →L[ℝ]
    WeakSobolevClosed.MeanZeroSpace (rank := rank) (ball (0 : Domain) r) :=
  (rawEnergy.comp (neumannDomain hr).subtypeL).codRestrict
    (WeakSobolevClosed.meanZeroGraph (ball (0 : Domain) r)) (fun z =>
      (WeakSobolevClosed.mem_meanZeroGraph_iff _ _).mpr ⟨weak_gradient_two z.val,
        (integral_congr_ae (FiniteMeasureThree.lower_ae _ _)).trans (mean_eq_zero hr z)⟩)

theorem energy_eq_baseInverse (hr : 0 < r) (z : ThirdNeumannOperator.Space rank hr) :
    energy hr z = NeumannSmoothIdentification.baseInverse hr
      (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z.val)) := by
  apply NeumannSmoothIdentification.unique_baseInverse hr
  exact full_variational hr z

theorem energy_injective (hr : 0 < r) : Function.Injective (energy (rank := rank) hr) := by
  intro z w he
  have hv := congrArg (WeakSobolevClosed.value (ball (0 : Domain) r)) he
  have hg := congrArg (WeakSobolevClosed.gradient (ball (0 : Domain) r)) he
  have hq : value (ball (0 : Domain) r) z.val = value (ball (0 : Domain) r) w.val :=
    FiniteMeasureThree.lower_injective (domainMeasure (ball (0 : Domain) r)) hv
  have hD : gradient (ball (0 : Domain) r) z.val = gradient (ball (0 : Domain) r) w.val :=
    FiniteMeasureThree.lower_injective (domainMeasure (ball (0 : Domain) r)) hg
  have hrows (i : Fin 4) : row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z.val) =
      row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) w.val) := by
    have hvrow : derivativeValueTwo i z.val = derivativeValueTwo i w.val := by
      simp only [derivativeValueTwo,ContinuousLinearMap.comp_apply,hD]
    have hw := weak_row_two w.val i
    rw [← hvrow] at hw
    exact FiniteMeasureThree.lower_injective (domainMeasure (ball (0 : Domain) r))
      (LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball _ _ _ (weak_row_two z.val i) hw)
  have hH : hessian (ball (0 : Domain) r) z.val = hessian (ball (0 : Domain) r) w.val := by
    apply Lp.ext
    have hrw (i : Fin 4) := Lp.ext_iff.mp (hrows i)
    filter_upwards [ae_all_iff.mpr hrw,
      ae_all_iff.mpr (fun i => row_ae (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z.val)),
      ae_all_iff.mpr (fun i => row_ae (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) w.val))]
      with x hh hz hw
    exact PiLp.ext fun i => (hz i).symm.trans ((hh i).trans (hw i))
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hq (Prod.ext hD hH)

theorem operator_injective (hr : 0 < r) : Function.Injective (operator (rank := rank) hr) := by
  intro z w he
  apply energy_injective hr
  rw [energy_eq_baseInverse,energy_eq_baseInverse]
  have hf : negativeLaplacian z.val = negativeLaplacian w.val := congrArg Subtype.val he
  rw [hf]

theorem norm_operator_le (hr : 0 < r) : ‖operator (rank := rank) hr‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  exact norm_negativeLaplacian_le z.val

theorem norm_energy_le (hr : 0 < r) (z : ThirdNeumannOperator.Space rank hr) :
    ‖energy hr z‖ ≤ (1+(8*r)^2)*
      ‖FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z.val)‖ := by
  rw [energy_eq_baseInverse]
  exact NeumannSmoothIdentification.norm_baseInverse_le hr _

end
end YangMillsUniqueness.Spatial.ThirdNeumannIdentification
