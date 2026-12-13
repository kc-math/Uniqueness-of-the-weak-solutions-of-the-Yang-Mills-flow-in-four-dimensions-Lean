import YangMillsUniqueness.Spatial.SmallCoulombRepresentative

/-!
# Strict L4 margin for the same actual H1 Coulomb representative

A non-strict branch bound and the genuine small-connection estimate
improve the same actual target to a strict bound when its actual
curvature is strictly smaller. No target regularity, gauge covariance
law or admissibility predicate is postulated by this reduction.
-/

namespace YangMillsUniqueness.Spatial.CoulombRepresentativeStrictMargin
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment CoulombBallSobolev SmallCoulombClosure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r ρ : ℝ}

def curvatureThreshold (ρ : ℝ) : ℝ := ρ / (1 + 4 * criticalConstant)

theorem curvatureThreshold_pos (hρ : 0 < ρ) : 0 < curvatureThreshold ρ := by
  unfold curvatureThreshold
  have hc := criticalConstant_nonneg
  positivity

theorem curvatureThreshold_slack (hρ : 0 < ρ) :
    2 * criticalConstant * curvatureThreshold ρ < ρ / 2 := by
  have hc := criticalConstant_nonneg
  unfold curvatureThreshold
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (show 0 < 1 + 4 * criticalConstant by positivity)).mpr
  nlinarith

theorem norm_four_le_curvature (hr : 0 < r) (A : Representative (rank := rank) c r)
    (hρ : 8 * criticalConstant * ρ ≤ 1) (hA : ‖A.four‖ ≤ ρ) :
    ‖A.four‖ ≤ 2 * criticalConstant * ‖A.curvature‖ := by
  have hsmall : 4 * criticalConstant * ‖A.four‖ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hA
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) criticalConstant_nonneg)
    have hn := mul_nonneg criticalConstant_nonneg (norm_nonneg A.four)
    nlinarith
  exact (SmallCoulombBall.small_connection_bounds c hr A.values A.gradient A.weak_gradient
    A.coulomb A.four A.four_ae hsmall).2.2

theorem norm_four_lt (hr : 0 < r) (A : Representative (rank := rank) c r)
    (hρ : 8 * criticalConstant * ρ ≤ 1) (hA : ‖A.four‖ ≤ ρ)
    (hF : 2 * criticalConstant * ‖A.curvature‖ < ρ) : ‖A.four‖ < ρ :=
  (norm_four_le_curvature hr A hρ hA).trans_lt hF

theorem norm_four_lt_of_curvature_le (hr : 0 < r) (A : Representative (rank := rank) c r)
    (hρ : 8 * criticalConstant * ρ ≤ 1) (hA : ‖A.four‖ ≤ ρ)
    {ε : ℝ} (hF : ‖A.curvature‖ ≤ ε) (hε : 2 * criticalConstant * ε < ρ) :
    ‖A.four‖ < ρ :=
  norm_four_lt hr A hρ hA
    ((mul_le_mul_of_nonneg_left hF (mul_nonneg (by norm_num) criticalConstant_nonneg)).trans_lt hε)

/-- A non-strict intrinsic curvature bound gives a strict half-radius
bound on this same actual representative. -/
theorem norm_four_lt_half_of_curvature_threshold (hr : 0 < r)
    (A : Representative (rank := rank) c r) (hρpos : 0 < ρ)
    (hρ : 8 * criticalConstant * ρ ≤ 1) (hA : ‖A.four‖ ≤ ρ)
    (hF : ‖A.curvature‖ ≤ curvatureThreshold ρ) : ‖A.four‖ < ρ / 2 :=
  ((norm_four_le_curvature hr A hρ hA).trans
    (mul_le_mul_of_nonneg_left hF (mul_nonneg (by norm_num) criticalConstant_nonneg))).trans_lt
      (curvatureThreshold_slack hρpos)

/-- A positive quantitative norm margin belongs to this actual target. -/
theorem exists_margin (hr : 0 < r) (A : Representative (rank := rank) c r)
    (hρ : 8 * criticalConstant * ρ ≤ 1) (hA : ‖A.four‖ ≤ ρ)
    (hF : 2 * criticalConstant * ‖A.curvature‖ < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ‖A.four‖ + ε ≤ ρ := by
  have h := norm_four_lt hr A hρ hA hF
  refine ⟨(ρ-‖A.four‖)/2,?_,?_⟩ <;> linarith

end
end YangMillsUniqueness.Spatial.CoulombRepresentativeStrictMargin
