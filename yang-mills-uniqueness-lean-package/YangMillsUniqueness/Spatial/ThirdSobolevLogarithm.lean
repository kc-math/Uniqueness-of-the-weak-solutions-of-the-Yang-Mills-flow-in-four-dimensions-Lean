import YangMillsUniqueness.Analysis.BoundedAlgebraExponential
import YangMillsUniqueness.Spatial.ThirdSobolevAlgebra

/-!
# Constructed exponential coordinates in actual W2,3

The actual bounded matrix product and its proved complete representation
give an analytic exponential and its identity derivative. The Banach
inverse function theorem constructs open W2,3 neighborhoods of zero and
the constant identity, with both inverse identities and a local analytic
logarithm. No elliptic inverse or gauge-openness conclusion is included.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevLogarithm
noncomputable section
open MeasureTheory Geometry Set Metric
open WeakCoulombAlignment ThirdSobolevAlgebra
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

theorem exponential_strict_zero : HasStrictFDerivAt (exponential (rank := rank) c hr)
    (ContinuousLinearMap.id ℝ (Space rank c r)) 0 :=
  BoundedAlgebraImage.exponential_strict_zero (data c hr)

def chart : OpenPartialHomeomorph (Space rank c r) (Space rank c r) :=
  BoundedAlgebraImage.chart (data c hr)

@[simp] theorem chart_apply (u : Space rank c r) : chart c hr u = exponential c hr u := rfl
theorem zero_mem_source : (0 : Space rank c r) ∈ (chart c hr).source :=
  BoundedAlgebraImage.zero_mem_source (data c hr)
theorem unit_mem_target : unit (rank := rank) c (r := r) ∈ (chart c hr).target :=
  BoundedAlgebraImage.unit_mem_target (data c hr)

def logarithm : Space rank c r → Space rank c r := BoundedAlgebraImage.localLog (data c hr)

theorem logarithm_exponential {u : Space rank c r} (hu : u ∈ (chart c hr).source) :
    logarithm c hr (exponential c hr u) = u := BoundedAlgebraImage.localLog_exponential (data c hr) hu

theorem exponential_logarithm {S : Space rank c r} (hS : S ∈ (chart c hr).target) :
    exponential c hr (logarithm c hr S) = S := BoundedAlgebraImage.exponential_localLog (data c hr) hS

@[simp] theorem logarithm_unit : logarithm (rank := rank) c hr (unit c) = 0 :=
  BoundedAlgebraImage.localLog_unit (data c hr)

theorem logarithm_analytic_unit : AnalyticAt ℝ (logarithm (rank := rank) c hr) (unit c) :=
  BoundedAlgebraImage.localLog_analytic_unit (data c hr)

theorem logarithm_strict_unit : HasStrictFDerivAt (logarithm (rank := rank) c hr)
    (ContinuousLinearMap.id ℝ (Space rank c r)) (unit c) :=
  BoundedAlgebraImage.localLog_strict_unit (data c hr)

end
end YangMillsUniqueness.Spatial.ThirdSobolevLogarithm
