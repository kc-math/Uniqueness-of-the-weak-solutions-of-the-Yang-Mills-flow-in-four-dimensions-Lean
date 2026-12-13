import YangMillsUniqueness.Spatial.GlobalCovariantTestDual

/-! Exact connection/flux differences in the actual global covariant
test and dual operators. The connection perturbation contains only a
critical commutator; the ordinary test gradients cancel exactly. -/
namespace YangMillsUniqueness.Spatial.GlobalCovariantDualDifference
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment GlobalCovariantTestDual
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem test_difference (a b : Connection rank) : testL a-testL b=bracketOnGraph (a-b) := by
  apply ContinuousLinearMap.ext
  intro z
  change (GlobalSobolevGraph.gradient z+bracketOnGraph a z)-
    (GlobalSobolevGraph.gradient z+bracketOnGraph b z)=bracketOnGraph (a-b) z
  have he := congrArg (fun L : H1 rank →L[ℝ] Flux rank => L z)
    ((bracketOnGraph (rank := rank)).map_sub a b)
  change bracketOnGraph (a-b) z=bracketOnGraph a z-bracketOnGraph b z at he
  exact (show (_+_)-(_+_)=bracketOnGraph a z-bracketOnGraph b z by abel).trans he.symm

theorem test_difference_apply (a b : Connection rank) (z : H1 rank) :
    testL a z-testL b z=WeakNeumannSolver.bracketL volume (a-b) (GlobalSobolevCritical.valueFour z) :=
  congrArg (fun L : H1 rank →L[ℝ] Flux rank => L z) (test_difference a b)

theorem norm_test_difference_le_gradient (a b : Connection rank) (z : H1 rank) :
    ‖testL a z-testL b z‖≤2*‖a-b‖*(SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevGraph.gradient z‖ := by
  rw [test_difference_apply]
  apply (WeakNeumannSolver.norm_bracketL_le volume _ _).trans
  exact (mul_le_mul_of_nonneg_left (GlobalSobolevCritical.norm_valueFour_le_gradient z) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm

def perturbation (a : Connection rank) : Flux rank →L[ℝ] StrongDual ℝ (H1 rank) :=
  ((ContinuousLinearMap.compL ℝ (H1 rank) (Flux rank) ℝ).flip (bracketOnGraph a)).comp (innerSL ℝ)

theorem perturbation_apply (a : Connection rank) (X : Flux rank) (z : H1 rank) :
    perturbation a X z=inner ℝ X (WeakNeumannSolver.bracketL volume a (GlobalSobolevCritical.valueFour z)) := rfl

theorem dual_connection_difference (a b : Connection rank) (X : Flux rank) :
    dualL a X-dualL b X=perturbation (a-b) X := by
  apply ContinuousLinearMap.ext
  intro z
  change inner ℝ X (testL a z)-inner ℝ X (testL b z)=_
  rw [←inner_sub_right,test_difference_apply]
  rfl

theorem dual_difference (a b : Connection rank) (X Y : Flux rank) :
    dualL a X-dualL b Y=dualL a (X-Y)+perturbation (a-b) Y := by
  calc
    _ = (dualL a X-dualL a Y)+(dualL a Y-dualL b Y) := by abel
    _ = _ := congrArg₂ (fun f g : StrongDual ℝ (H1 rank) => f+g)
      ((dualL a).map_sub X Y).symm (dual_connection_difference a b Y)

theorem norm_perturbation_apply_le_gradient (a : Connection rank) (X : Flux rank) (z : H1 rank) :
    ‖perturbation a X z‖≤2*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖*‖X‖*‖GlobalSobolevGraph.gradient z‖ := by
  rw [perturbation_apply]
  calc
    _ ≤ ‖X‖*‖WeakNeumannSolver.bracketL volume a (GlobalSobolevCritical.valueFour z)‖ := norm_inner_le_norm _ _
    _ ≤ ‖X‖*(2*‖a‖*‖GlobalSobolevCritical.valueFour z‖) :=
      mul_le_mul_of_nonneg_left (WeakNeumannSolver.norm_bracketL_le volume _ _) (norm_nonneg X)
    _ ≤ ‖X‖*(2*‖a‖*((SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevGraph.gradient z‖)) := by
      gcongr
      exact GlobalSobolevCritical.norm_valueFour_le_gradient z
    _ = _ := by ring

theorem norm_perturbation_apply_le (a : Connection rank) (X : Flux rank) :
    ‖perturbation a X‖≤2*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖*‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  exact (norm_perturbation_apply_le_gradient a X z).trans
    (mul_le_mul_of_nonneg_left (GlobalSobolevGraph.norm_gradient_le z) (by positivity))

theorem norm_dual_difference_le (a b : Connection rank) (X Y : Flux rank) :
    ‖dualL a X-dualL b Y‖≤bound a*‖X-Y‖+
      2*(SmoothBallSobolev.smoothConstant : ℝ)*‖a-b‖*‖Y‖ := by
  rw [dual_difference]
  exact (norm_add_le _ _).trans (add_le_add (norm_dualL_apply_le a _) (norm_perturbation_apply_le _ _))

end
end YangMillsUniqueness.Spatial.GlobalCovariantDualDifference
