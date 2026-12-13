import YangMillsUniqueness.Spatial.ScalarUnitNeumannThree
import YangMillsUniqueness.Spatial.ScalarBallScaling

/-!
# A radius-independent scalar L3 Neumann Hessian estimate

The actual unit-ball theorem discharges the hypothesis of the proved
affine-scaling reduction. Thus one finite constant controls the full
classical Euclidean Hessian on every positive-radius centered four-ball.
No Neumann inverse, closed-range assertion or elliptic estimate is an
input. Transfer to matrix fields and actual weak L3 solutions is separate.
-/

namespace YangMillsUniqueness.Spatial.ScalarNeumannThree
noncomputable section
open MeasureTheory Geometry Set Metric
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

def constant : ℝ := ScalarUnitNeumannThree.constant

theorem constant_nonneg : 0 ≤ constant := ScalarUnitNeumannThree.constant_nonneg

/-- The constant is independent of the radius and of the smooth potential. -/
theorem hessian_eLpNorm_le {r : ℝ} (hr : 0 < r) (u : Domain → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x, ‖x‖=r → fderiv ℝ u x x=0)
    (hm : (∫ x in ball (0 : Domain) r, u x)=0) :
    eLpNorm (NewtonCompactHessianThree.hessian u) 3 (domainMeasure (ball (0 : Domain) r)) ≤
      ENNReal.ofReal constant*eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) r)) :=
  ScalarBallScaling.transfer_unit_estimate (ENNReal.ofReal constant)
    (fun v hv hνv hmv => ScalarUnitNeumannThree.hessian_eLpNorm_le v hv hνv hmv) hr hu hν hm

end
end YangMillsUniqueness.Spatial.ScalarNeumannThree
