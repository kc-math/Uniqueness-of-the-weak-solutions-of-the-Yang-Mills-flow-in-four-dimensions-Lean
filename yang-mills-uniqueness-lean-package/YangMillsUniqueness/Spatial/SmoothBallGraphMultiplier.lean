import YangMillsUniqueness.Spatial.SmoothBallMultiplier
import YangMillsUniqueness.Spatial.SobolevTraceLinear

/-! Smooth scalar multiplication on the actual full H1 ball graph,
as a bounded map, including its canonical boundary trace. -/

namespace YangMillsUniqueness.Spatial.SmoothBallGraphMultiplier
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed SobolevTraceLinear
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)
  (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)

def valueMap : Space rank c r →L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  (SmoothBallMultiplier.multiply c r f hf.continuous).comp graphValue

def gradientMap : Space rank c r →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  (SmoothBallMultiplier.derivativeTerm c r f (hf.of_le (by simp))).comp graphValue +
    (SmoothBallMultiplier.multiply c r f hf.continuous).comp graphGradient

include hr in
theorem weak_gradient (z : Space rank c r) :
    WeakGradient (ball c r) (valueMap c f hf z) (gradientMap c f hf z) :=
  SmoothBallMultiplier.weakGradient_product c hr f hf (graphValue z) (graphGradient z)
    (SobolevTraceLinear.weak_gradient z)

def multiply : Space rank c r →L[ℝ] Space rank c r :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp
    ((valueMap c f hf).prod (gradientMap c f hf))).codRestrict
      (weakGraph (ball c r)) (fun z => (mem_weakGraph_iff _ _).mpr (weak_gradient c hr f hf z))

@[simp] theorem graphValue_multiply (z : Space rank c r) :
    graphValue (multiply c hr f hf z) = SmoothBallMultiplier.multiply c r f hf.continuous (graphValue z) := rfl

@[simp] theorem graphGradient_multiply (z : Space rank c r) :
    graphGradient (multiply c hr f hf z) =
      SmoothBallMultiplier.productGradient c r f (hf.of_le (by simp)) (graphValue z) (graphGradient z) := rfl

theorem trace_multiply (z : Space rank c r) :
    traceL hr (multiply c hr f hf z) =
      SmoothBallMultiplier.boundaryMultiply c r f hf.continuous (traceL hr z) := by
  exact SmoothBallMultiplier.trace_product c hr f hf (graphValue z) (graphGradient z)
    (SobolevTraceLinear.weak_gradient z)

theorem value_ae (z : Space rank c r) :
    graphValue (multiply c hr f hf z) =ᵐ[domainMeasure (ball c r)] fun x => f x • graphValue z x :=
  SmoothBallMultiplier.multiply_ae c r f hf.continuous _

theorem gradient_ae (z : Space rank c r) :
    graphGradient (multiply c hr f hf z) =ᵐ[domainMeasure (ball c r)]
      WeakCutoff.cutoffGradient f (graphValue z) (graphGradient z) :=
  SmoothBallMultiplier.productGradient_ae c r f (hf.of_le (by simp)) _ _

end
end YangMillsUniqueness.Spatial.SmoothBallGraphMultiplier
