import YangMillsUniqueness.Gauge.SobolevGroupGauge
import YangMillsUniqueness.Spatial.ThirdSobolevLieExponential

/-!
# The actual W2,3 exponential as a weak proper-group gauge

The same value and spatial derivative are faithfully lowered to L2 and
retain the actual weak gradient. The negative exponential is identified
with the transpose of this actual gauge.
-/

namespace YangMillsUniqueness.Gauge.ThirdSobolevGroupGauge
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r) (G : ClosedMatrixGroup rank)

def exponential (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) : SobolevGroupGauge.Data G c r where
  value := ⟨FiniteMeasureThree.lower (domainMeasure (ball c r))
    (value (ball c r) (ThirdSobolevAlgebra.exponential c hr u)),by
    filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball c r))
      (value (ball c r) (ThirdSobolevAlgebra.exponential c hr u)),
      ThirdSobolevLieExponential.exponential_mem c hr G u hu] with x he hG
    rw [he]
    exact hG⟩
  derivative := FiniteMeasureThree.lower (domainMeasure (ball c r))
    (gradient (ball c r) (ThirdSobolevAlgebra.exponential c hr u))
  weak_gradient := ThirdSobolevExt.lower_weak (ball c r) _ _
    (weak_gradient (ball c r) (ThirdSobolevAlgebra.exponential c hr u))

theorem value_ae (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) :
    (exponential c hr G u hu).value.val =ᵐ[domainMeasure (ball c r)]
      value (ball c r) (ThirdSobolevAlgebra.exponential c hr u) := FiniteMeasureThree.lower_ae _ _
theorem derivative_ae (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) :
    (exponential c hr G u hu).derivative =ᵐ[domainMeasure (ball c r)]
      gradient (ball c r) (ThirdSobolevAlgebra.exponential c hr u) := FiniteMeasureThree.lower_ae _ _
theorem transpose_ae (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) :
    (fun x => MatrixFiber.transpose ((exponential c hr G u hu).value.val x)) =ᵐ[domainMeasure (ball c r)]
      value (ball c r) (ThirdSobolevAlgebra.exponential c hr (-u)) := by
  filter_upwards [value_ae c hr G u hu,ThirdSobolevLieExponential.exponential_neg_transpose c hr G u hu]
    with x hv ht
  exact (congrArg MatrixFiber.transpose hv).trans ht.symm

end
end YangMillsUniqueness.Gauge.ThirdSobolevGroupGauge
