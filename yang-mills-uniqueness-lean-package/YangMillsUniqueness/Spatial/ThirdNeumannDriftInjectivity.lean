import YangMillsUniqueness.Spatial.NonlinearCoulombDerivative
import YangMillsUniqueness.Spatial.ThirdNeumannIdentification
import YangMillsUniqueness.Spatial.BallCriticalNeumannInverse

/-!
# Actual injectivity of the Coulomb linearization on the W2,3 Neumann domain

The existing full-ball L2 Neumann inverse identifies the same gradient.
Its critical L4 bound makes the literal drift a strict contraction on
compatible L2 forcing. Thus the actual W2,3 linearization has no kernel
for a sufficiently small normal Coulomb coefficient. No L3 inverse,
surjectivity, or nonlinear local openness is assumed or concluded.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannDriftInjectivity
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdNeumannOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

def lowerSource (z : ThirdNeumannOperator.Space rank hr) : NeumannHessianOperator.Forcing rank r :=
  ⟨FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z.val),
    source_mean_eq_zero hr z⟩

theorem base_gradient_eq (z : ThirdNeumannOperator.Space rank hr) :
    NeumannSmoothIdentification.baseGradient hr (lowerSource hr z).val = gradientTwo z.val := by
  exact (congrArg (WeakSobolevClosed.gradient (ball (0 : Domain) r))
    (ThirdNeumannIdentification.energy_eq_baseInverse hr z)).symm

theorem drift_lower_eq (a : NonlinearCoulombData.Coefficient rank 0 r)
    (z : ThirdNeumannOperator.Space rank hr) :
    FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (ThirdSobolevDrift.drift 0 hr a z.val) =
      BallCriticalNeumannInverse.rawCorrection rank hr a (lowerSource hr z) := by
  apply Lp.ext
  filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
      (ThirdSobolevDrift.drift 0 hr a z.val),
    ThirdSobolevDrift.drift_ae 0 hr a z.val,
    CoulombDriftCompatibility.contraction_ae (domainMeasure (ball (0 : Domain) r)) a
      (BallNeumannCriticalGradient.gradientFour hr (lowerSource hr z)),
    BallNeumannCriticalGradient.gradientFour_ae hr (lowerSource hr z),
    FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
      (gradient (ball (0 : Domain) r) z.val)] with x hl hd hc hfour hg
  change _ = CoulombDriftCompatibility.contraction (domainMeasure (ball (0 : Domain) r)) a
    (BallNeumannCriticalGradient.gradientFour hr (lowerSource hr z)) x
  rw [hl,hd,hc,hfour,base_gradient_eq]
  exact congrArg (CoulombDriftCompatibility.pointwise (a x)) hg.symm

theorem laplacian_eq (z : Graph rank r) :
    NonlinearCoulombDerivative.laplacian 0 z = -negativeLaplacian z := by
  apply Lp.ext
  filter_upwards [NonlinearCoulombDerivative.laplacian_ae 0 z,negativeLaplacian_ae z,
    Lp.coeFn_neg (negativeLaplacian z)] with x hL hN hn
  rw [hL,hn]
  change _ = -negativeLaplacian z x
  rw [hN,neg_neg]

theorem kernel_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1)
    (z : ThirdNeumannOperator.Space rank hr)
    (hz : NonlinearCoulombDerivative.linearization 0 hr a z.val = 0) : z = 0 := by
  have he : negativeLaplacian z.val = ThirdSobolevDrift.drift 0 hr a z.val := by
    rw [NonlinearCoulombDerivative.linearization_eq] at hz
    change NonlinearCoulombDerivative.laplacian 0 z.val+ThirdSobolevDrift.drift 0 hr a z.val=0 at hz
    rw [laplacian_eq] at hz
    exact neg_add_eq_zero.mp hz
  have hf : lowerSource hr z = BallCriticalNeumannInverse.correction rank hr a ha (lowerSource hr z) := by
    apply Subtype.ext
    change FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z.val) = _
    rw [he,drift_lower_eq]
    rfl
  have hn := BallCriticalNeumannInverse.norm_correction_apply_le rank hr a ha (lowerSource hr z)
  rw [← hf] at hn
  have hfzero : lowerSource hr z = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (lowerSource hr z)]
  apply ThirdNeumannIdentification.operator_injective hr
  apply Subtype.ext
  change negativeLaplacian z.val = negativeLaplacian (0 : Graph rank r)
  rw [map_zero]
  apply FiniteMeasureThree.lower_injective (domainMeasure (ball (0 : Domain) r))
  simpa only [lowerSource, ZeroMemClass.coe_zero, map_zero] using congrArg Subtype.val hfzero

theorem linearization_injective (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1) :
    Function.Injective (fun z : ThirdNeumannOperator.Space rank hr =>
      NonlinearCoulombDerivative.linearization 0 hr a z.val) := by
  intro z w he
  dsimp only at he
  apply sub_eq_zero.mp
  apply kernel_zero hr a ha hs (z-w)
  change NonlinearCoulombDerivative.linearization 0 hr a (z.val-w.val)=0
  rw [map_sub,he,sub_self]

end
end YangMillsUniqueness.Spatial.ThirdNeumannDriftInjectivity
