import YangMillsUniqueness.Spatial.GlobalSobolevCritical

/-! Actual restriction of the complete global H1 graph to native L4
and L2 classes. Restriction is contractive and preserves the literal
weak graph value. No derivative of a ball zero extension is asserted. -/
namespace YangMillsUniqueness.Spatial.NativeSobolevCritical
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ)

def two : GlobalSobolevGraph.Value rank →L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)) :=
  LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball b r)

theorem two_ae (q : GlobalSobolevGraph.Value rank) :
    two b r q =ᵐ[domainMeasure (ball b r)] q := LpToLpRestrictCLM_coeFn ℝ (ball b r) q

theorem norm_two_le (q : GlobalSobolevGraph.Value rank) : ‖two b r q‖≤‖q‖ :=
  norm_Lp_toLp_restrict_le (ball b r) q

def four : GlobalSobolevGraph.Space rank →L[ℝ] Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)) :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 4 (ball b r)).comp
    (GlobalSobolevCritical.valueFour (rank := rank))

theorem four_ae (q : GlobalSobolevGraph.Space rank) :
    four b r q =ᵐ[domainMeasure (ball b r)] GlobalSobolevGraph.value q :=
  (LpToLpRestrictCLM_coeFn ℝ (ball b r) (GlobalSobolevCritical.valueFour q)).trans
    (ae_restrict_of_ae (GlobalSobolevCritical.valueFour_ae q))

theorem norm_four_le_gradient (q : GlobalSobolevGraph.Space rank) :
    ‖four b r q‖≤(SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevGraph.gradient q‖ :=
  (norm_Lp_toLp_restrict_le (ball b r) (GlobalSobolevCritical.valueFour q)).trans
    (GlobalSobolevCritical.norm_valueFour_le_gradient q)

theorem norm_four_le (q : GlobalSobolevGraph.Space rank) :
    ‖four b r q‖≤(SmoothBallSobolev.smoothConstant : ℝ)*‖q‖ :=
  (norm_four_le_gradient b r q).trans (mul_le_mul_of_nonneg_left
    (GlobalSobolevGraph.norm_gradient_le q) SmoothBallSobolev.smoothConstant.coe_nonneg)

theorem norm_four_operator_le : ‖four (rank := rank) b r‖≤(SmoothBallSobolev.smoothConstant : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ SmoothBallSobolev.smoothConstant.coe_nonneg (norm_four_le b r)

end
end YangMillsUniqueness.Spatial.NativeSobolevCritical
