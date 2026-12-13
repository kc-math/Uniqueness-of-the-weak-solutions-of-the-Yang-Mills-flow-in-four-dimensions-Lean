import YangMillsUniqueness.Spatial.ThirdNeumannCriticalInverseThree
import YangMillsUniqueness.Spatial.SmallCoulombBall

/-!
# A genuine positive threshold for both Coulomb inverse conditions

The L3 drift coefficient includes the norm of the actual constructed
W2,3 inverse and therefore retains its radius dependence. The explicit
threshold has strict slack, so even a non-strict coefficient bound at
the threshold implies both strict inverse conditions. It also gives
the small-connection absorption threshold used for actual H1 targets.
-/

namespace YangMillsUniqueness.Spatial.CoulombChartSmallness
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment CoulombBallSobolev
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable (rank : ℕ) {r : ℝ} (hr : 0 < r)

def thirdCoefficient : ℝ :=
  ThirdNeumannCompatibleDrift.coefficientConstant (r := r) *
    ‖ThirdNeumannInverseThree.inverse (rank := rank) hr‖

theorem thirdCoefficient_nonneg : 0 ≤ thirdCoefficient rank hr :=
  mul_nonneg (ThirdNeumannCompatibleDrift.coefficientConstant_nonneg hr)
    (norm_nonneg (ThirdNeumannInverseThree.inverse (rank := rank) hr))

def secondCoefficient : ℝ := 136 * (SmoothBallSobolev.smoothConstant : ℝ)

theorem secondCoefficient_nonneg : 0 ≤ secondCoefficient := by
  unfold secondCoefficient
  positivity

def totalCoefficient : ℝ := thirdCoefficient rank hr + secondCoefficient + 8 * criticalConstant

theorem totalCoefficient_nonneg : 0 ≤ totalCoefficient rank hr := by
  unfold totalCoefficient
  exact add_nonneg (add_nonneg (thirdCoefficient_nonneg rank hr) secondCoefficient_nonneg)
    (mul_nonneg (by norm_num) criticalConstant_nonneg)

def threshold : ℝ := 1 / (2 * (1 + totalCoefficient rank hr))

theorem threshold_pos : 0 < threshold rank hr := by
  unfold threshold
  have h := totalCoefficient_nonneg rank hr
  positivity

private theorem mul_reciprocal_lt_half {c d : ℝ} (hd : 0 ≤ d) (hc : c ≤ d) :
    c * (1 / (2 * (1+d))) < 1/2 := by
  rw [mul_one_div]
  apply (div_lt_iff₀ (show 0 < 2 * (1+d) by positivity)).mpr
  nlinarith

theorem thirdCoefficient_threshold_lt_half :
    thirdCoefficient rank hr * threshold rank hr < 1/2 := by
  apply mul_reciprocal_lt_half (totalCoefficient_nonneg rank hr)
  have h2 := secondCoefficient_nonneg
  have hc := criticalConstant_nonneg
  unfold totalCoefficient
  linarith

theorem secondCoefficient_threshold_lt_half :
    secondCoefficient * threshold rank hr < 1/2 := by
  apply mul_reciprocal_lt_half (totalCoefficient_nonneg rank hr)
  have h3 := thirdCoefficient_nonneg rank hr
  have hc := criticalConstant_nonneg
  unfold totalCoefficient
  linarith

theorem critical_threshold_lt_half :
    8 * criticalConstant * threshold rank hr < 1/2 := by
  apply mul_reciprocal_lt_half (totalCoefficient_nonneg rank hr)
  have h3 := thirdCoefficient_nonneg rank hr
  have h2 := secondCoefficient_nonneg
  unfold totalCoefficient
  linarith

theorem size_three_lt_one (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : ‖a‖ ≤ threshold rank hr) : ThirdNeumannCriticalInverseThree.size hr a < 1 := by
  have h := (mul_le_mul_of_nonneg_left ha (thirdCoefficient_nonneg rank hr)).trans_lt
    (thirdCoefficient_threshold_lt_half rank hr)
  change thirdCoefficient rank hr * ‖a‖ < 1
  linarith

theorem size_two_lt_one (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : ‖a‖ ≤ threshold rank hr) : BallCriticalNeumannInverse.size rank a < 1 := by
  have h := (mul_le_mul_of_nonneg_left ha secondCoefficient_nonneg).trans_lt
    (secondCoefficient_threshold_lt_half rank hr)
  change secondCoefficient * ‖a‖ < 1
  linarith

/-- A single non-strict L4 bound supplies the two strict inverse hypotheses
and the actual small-connection absorption condition. -/
theorem bounds_of_norm_le {ρ : ℝ} (hρ : ρ ≤ threshold rank hr)
    (a : NonlinearCoulombData.Coefficient rank 0 r) (ha : ‖a‖ ≤ ρ) :
    ThirdNeumannCriticalInverseThree.size hr a < 1 ∧
      BallCriticalNeumannInverse.size rank a < 1 ∧ 8 * criticalConstant * ρ ≤ 1 := by
  refine ⟨size_three_lt_one rank hr a (ha.trans hρ),size_two_lt_one rank hr a (ha.trans hρ),?_⟩
  have h := (mul_le_mul_of_nonneg_left hρ
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) criticalConstant_nonneg)).trans_lt
      (critical_threshold_lt_half rank hr)
  linarith

end
end YangMillsUniqueness.Spatial.CoulombChartSmallness
