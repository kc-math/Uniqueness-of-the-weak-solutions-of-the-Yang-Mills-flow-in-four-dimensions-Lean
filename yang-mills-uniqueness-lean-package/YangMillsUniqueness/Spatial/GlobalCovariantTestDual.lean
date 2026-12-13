import YangMillsUniqueness.Spatial.GlobalSobolevCritical
import YangMillsUniqueness.Spatial.WeakNeumannSolver

/-! Actual covariant H1 test operator and its bounded dual pairing.
This constructs a possible dual velocity, not a curvature time identity. -/

namespace YangMillsUniqueness.Spatial.GlobalCovariantTestDual
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}
abbrev H1 (rank : ℕ) := GlobalSobolevGraph.Space rank
abbrev Flux (rank : ℕ) := Lp (CoefficientFiber rank) 2 (volume : Measure Domain)
abbrev Connection (rank : ℕ) := Lp (CoefficientFiber rank) 4 (volume : Measure Domain)

def testL (a : Connection rank) : H1 rank →L[ℝ] Flux rank :=
  GlobalSobolevGraph.gradient+(WeakNeumannSolver.bracketL volume a).comp GlobalSobolevCritical.valueFour

def bound (a : Connection rank) : ℝ := 1+2*‖a‖*(SmoothBallSobolev.smoothConstant : ℝ)

def bracketOnGraph : Connection rank →L[ℝ] H1 rank →L[ℝ] Flux rank :=
  ((ContinuousLinearMap.compL ℝ (H1 rank) (Lp (MatrixFiber rank) 4 (volume : Measure Domain))
    (Flux rank)).flip GlobalSobolevCritical.valueFour).comp (WeakNeumannSolver.bracketL volume)

theorem continuous_testL : Continuous (testL (rank := rank)) :=
  continuous_const.add (bracketOnGraph (rank := rank)).continuous

theorem bound_nonneg (a : Connection rank) : 0≤bound a := by unfold bound; positivity

theorem norm_testL_apply_le_gradient (a : Connection rank) (z : H1 rank) :
    ‖testL a z‖≤bound a*‖GlobalSobolevGraph.gradient z‖ := by
  change ‖GlobalSobolevGraph.gradient z+WeakNeumannSolver.bracketL volume a (GlobalSobolevCritical.valueFour z)‖≤_
  calc
    _ ≤ ‖GlobalSobolevGraph.gradient z‖+2*‖a‖*‖GlobalSobolevCritical.valueFour z‖ :=
      (norm_add_le _ _).trans (add_le_add_right (WeakNeumannSolver.norm_bracketL_le volume _ _) _)
    _ ≤ ‖GlobalSobolevGraph.gradient z‖+2*‖a‖*((SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevGraph.gradient z‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (GlobalSobolevCritical.norm_valueFour_le_gradient z) (by positivity)) _
    _ = _ := by unfold bound; ring

theorem norm_testL_apply_le (a : Connection rank) (z : H1 rank) : ‖testL a z‖≤bound a*‖z‖ :=
  (norm_testL_apply_le_gradient a z).trans (mul_le_mul_of_nonneg_left
    (GlobalSobolevGraph.norm_gradient_le z) (bound_nonneg a))

theorem norm_testL_le (a : Connection rank) : ‖testL a‖≤bound a :=
  ContinuousLinearMap.opNorm_le_bound _ (bound_nonneg a) (norm_testL_apply_le a)

theorem testL_ae (a : Connection rank) (z : H1 rank) : testL a z =ᵐ[volume]
    fun x => GlobalSobolevGraph.gradient z x+
      WeakNeumannSolver.coefficientBracket (a x) (GlobalSobolevGraph.value z x) := by
  filter_upwards [Lp.coeFn_add (GlobalSobolevGraph.gradient z)
      (WeakNeumannSolver.bracketL volume a (GlobalSobolevCritical.valueFour z)),
    WeakNeumannSolver.bracketL_ae volume a (GlobalSobolevCritical.valueFour z),
    GlobalSobolevCritical.valueFour_ae z] with x he hb hv
  change testL a z x=_ at he
  rw [he]
  change GlobalSobolevGraph.gradient z x+
    WeakNeumannSolver.bracketL volume a (GlobalSobolevCritical.valueFour z) x=_
  rw [hb,hv]

def dualL (a : Connection rank) : Flux rank →L[ℝ] StrongDual ℝ (H1 rank) :=
  ((ContinuousLinearMap.compL ℝ (H1 rank) (Flux rank) ℝ).flip (testL a)).comp (innerSL ℝ)

theorem continuous_dualL : Continuous (dualL (rank := rank)) :=
  (((ContinuousLinearMap.compL ℝ (H1 rank) (Flux rank) ℝ).flip).continuous.comp
    continuous_testL).clm_comp continuous_const

theorem dualL_apply (a : Connection rank) (X : Flux rank) (z : H1 rank) :
    dualL a X z=inner ℝ X (testL a z) := rfl

theorem norm_dualL_apply_le (a : Connection rank) (X : Flux rank) : ‖dualL a X‖≤bound a*‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (bound_nonneg a) (norm_nonneg X))
  intro z
  rw [dualL_apply]
  calc
    _ ≤ ‖X‖*‖testL a z‖ := norm_inner_le_norm _ _
    _ ≤ ‖X‖*(bound a*‖z‖) := mul_le_mul_of_nonneg_left (norm_testL_apply_le a z) (norm_nonneg X)
    _ = _ := by ring

end
end YangMillsUniqueness.Spatial.GlobalCovariantTestDual
