import YangMillsUniqueness.Spatial.NonlinearCoulombNeumann
import YangMillsUniqueness.Spatial.ThirdNeumannDriftInjectivity

/-!
# The actual critical L3 drift on compatible Neumann forcing

The literal L4-by-L12 commutator is bounded in L3. Full weak normal
Coulomb testing proves its actual integral vanishes, so its restriction
to the real W2,3 Neumann domain takes values in compatible forcing.
The genuine nonlinear derivative is identified with the negative of
the positive Neumann operator minus this drift. No inverse is assumed.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannCompatibleDrift
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

abbrev Coefficient (rank : ℕ) (r : ℝ) := NonlinearCoulombData.Coefficient rank (0 : Domain) r

def coefficientConstant : ℝ := 8*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)

theorem coefficientConstant_nonneg (hr : 0 < r) : 0 ≤ coefficientConstant (r := r) := by
  unfold coefficientConstant
  positivity

theorem compatible (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (z : ThirdNeumannOperator.Space rank hr) :
    integralL (ThirdSobolevDrift.drift 0 hr a z.val)=0 := by
  rw [integralL_apply]
  exact ThirdSobolevDrift.integral_drift_eq_zero 0 hr a ha z.val

def drift (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    ThirdNeumannOperator.Space rank hr →L[ℝ] Forcing rank r :=
  ((ThirdSobolevDrift.drift 0 hr a).comp (neumannDomain (rank := rank) hr).subtypeL).codRestrict
    compatibleForcing (compatible hr a ha)

theorem drift_value (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (z : ThirdNeumannOperator.Space rank hr) :
    (drift hr a ha z).val=ThirdSobolevDrift.drift 0 hr a z.val := rfl

theorem norm_drift_apply_le (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (z : ThirdNeumannOperator.Space rank hr) :
    ‖drift hr a ha z‖≤coefficientConstant (r := r)*‖a‖*‖z‖ :=
  ThirdSobolevDrift.norm_drift_apply_le 0 hr a z.val

theorem norm_drift_le (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    ‖drift hr a ha‖≤coefficientConstant (r := r)*‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (coefficientConstant_nonneg hr) (norm_nonneg a))
    (norm_drift_apply_le hr a ha)

def equation (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    ThirdNeumannOperator.Space rank hr →L[ℝ] Forcing rank r := operator (rank := rank) hr-drift hr a ha

theorem nonlinear_linearization_eq (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    NonlinearCoulombNeumann.linearization hr a = -operator (rank := rank) hr+drift hr a ha := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  have hv := congrArg (fun L : ThirdNeumannOperator.Space rank hr →L[ℝ] ForcingValue rank r => L z)
    (NonlinearCoulombNeumann.linearization_value hr a ha)
  change (NonlinearCoulombNeumann.linearization hr a z).val=
    NonlinearCoulombDerivative.linearization 0 hr a z.val at hv
  calc
    _ = NonlinearCoulombDerivative.linearization 0 hr a z.val := hv
    _ = NonlinearCoulombDerivative.laplacian 0 z.val+ThirdSobolevDrift.drift 0 hr a z.val :=
      congrArg (fun L : Graph rank r →L[ℝ] ForcingValue rank r => L z.val)
        (NonlinearCoulombDerivative.linearization_eq 0 hr a)
    _ = -negativeLaplacian z.val+ThirdSobolevDrift.drift 0 hr a z.val :=
      congrArg (fun q => q+ThirdSobolevDrift.drift 0 hr a z.val)
        (ThirdNeumannDriftInjectivity.laplacian_eq z.val)
    _ = _ := rfl

theorem nonlinear_linearization_eq_neg_equation (a : Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    NonlinearCoulombNeumann.linearization hr a = -equation hr a ha := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  have he : (NonlinearCoulombNeumann.linearization hr a z).val =
      -negativeLaplacian z.val+ThirdSobolevDrift.drift 0 hr a z.val :=
    congrArg (fun L : ThirdNeumannOperator.Space rank hr →L[ℝ] Forcing rank r => (L z).val)
      (nonlinear_linearization_eq hr a ha)
  change (NonlinearCoulombNeumann.linearization hr a z).val =
    -(negativeLaplacian z.val-ThirdSobolevDrift.drift 0 hr a z.val)
  exact he.trans (by abel)

end
end YangMillsUniqueness.Spatial.ThirdNeumannCompatibleDrift
