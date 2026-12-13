import YangMillsUniqueness.Spatial.BoundedCriticalH1Multiplier

/-!
# Full H1 conjugation tests for bounded critical weak gauges

Two actual bounded W1,4 fields multiply every actual H1 test. The
transpose of their product gives the pullback test, with its literal
value and weak gradient. No W2,3 regularity of either field is used.
-/

namespace YangMillsUniqueness.Spatial.BoundedGaugeConjugationTests
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BoundedCriticalH1Multiplier
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def pullTest (T S : Field rank c r) (w : SobolevTraceLinear.Space rank c r) :
    SobolevTraceLinear.Space rank c r :=
  ThirdSobolevH1Multiplier.transposeTest c
    (rightProduct c hr (leftProduct c hr S (ThirdSobolevH1Multiplier.transposeTest c w)) T)

theorem pullTest_value_ae (T S : Field rank c r) (w : SobolevTraceLinear.Space rank c r) :
    SobolevTraceLinear.graphValue (pullTest c hr T S w) =ᵐ[domainMeasure (ball c r)] fun x =>
      MatrixFiber.transpose (T.value x)*SobolevTraceLinear.graphValue w x*
        MatrixFiber.transpose (S.value x) := by
  let W := ThirdSobolevH1Multiplier.transposeTest c w
  let P := leftProduct c hr S W
  let R := rightProduct c hr P T
  filter_upwards [ThirdSobolevH1Multiplier.transposeTest_value_ae c R,
    rightValue_ae c P T,leftValue_ae c S W,
    ThirdSobolevH1Multiplier.transposeTest_value_ae c w] with x hQ hR hP hW
  change SobolevTraceLinear.graphValue (pullTest c hr T S w) x =
    MatrixFiber.transpose (SobolevTraceLinear.graphValue R x) at hQ
  change SobolevTraceLinear.graphValue R x =
    SobolevTraceLinear.graphValue P x*T.value x at hR
  change SobolevTraceLinear.graphValue P x = S.value x*SobolevTraceLinear.graphValue W x at hP
  change SobolevTraceLinear.graphValue W x = MatrixFiber.transpose (SobolevTraceLinear.graphValue w x) at hW
  rw [hQ,hR,hP,hW]
  simp only [MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose,mul_assoc]

theorem pullTest_gradient_ae (T S : Field rank c r) (w : SobolevTraceLinear.Space rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      SobolevTraceLinear.graphGradient (pullTest c hr T S w) x i =
        MatrixFiber.transpose (T.gradient x i)*SobolevTraceLinear.graphValue w x*MatrixFiber.transpose (S.value x) +
        MatrixFiber.transpose (T.value x)*SobolevTraceLinear.graphGradient w x i*MatrixFiber.transpose (S.value x) +
        MatrixFiber.transpose (T.value x)*SobolevTraceLinear.graphValue w x*MatrixFiber.transpose (S.gradient x i) := by
  let W := ThirdSobolevH1Multiplier.transposeTest c w
  let P := leftProduct c hr S W
  let R := rightProduct c hr P T
  filter_upwards [ThirdSobolevH1Multiplier.transposeTest_gradient_ae c R,
    rightGradient_ae c hr P T,leftGradient_ae c hr S W,leftValue_ae c S W,
    ThirdSobolevH1Multiplier.transposeTest_value_ae c w,
    ThirdSobolevH1Multiplier.transposeTest_gradient_ae c w] with x hQ hR hP hPv hW hDW
  intro i
  have hqi := congrArg (fun v : CoefficientFiber rank => v i) hQ
  change SobolevTraceLinear.graphGradient (pullTest c hr T S w) x i =
    MatrixFiber.transpose (SobolevTraceLinear.graphGradient R x i) at hqi
  rw [hqi]
  have hri := congrArg (fun v : CoefficientFiber rank => v i) hR
  change SobolevTraceLinear.graphGradient R x i =
    SobolevTraceLinear.graphGradient P x i*T.value x + SobolevTraceLinear.graphValue P x*T.gradient x i at hri
  have hpi := congrArg (fun v : CoefficientFiber rank => v i) hP
  change SobolevTraceLinear.graphGradient P x i =
    S.gradient x i*SobolevTraceLinear.graphValue W x + S.value x*SobolevTraceLinear.graphGradient W x i at hpi
  have hdwi := congrArg (fun v : CoefficientFiber rank => v i) hDW
  change SobolevTraceLinear.graphGradient W x i = MatrixFiber.transpose (SobolevTraceLinear.graphGradient w x i) at hdwi
  change SobolevTraceLinear.graphValue P x = S.value x*SobolevTraceLinear.graphValue W x at hPv
  change SobolevTraceLinear.graphValue W x = MatrixFiber.transpose (SobolevTraceLinear.graphValue w x) at hW
  rw [hri,hpi,hPv,hW,hdwi]
  simp only [MatrixFiber.transpose_add,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]
  noncomm_ring

end
end YangMillsUniqueness.Spatial.BoundedGaugeConjugationTests
