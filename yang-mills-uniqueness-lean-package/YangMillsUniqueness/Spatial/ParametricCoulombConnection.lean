import YangMillsUniqueness.Spatial.ParametricCoulombData

/-!
# Weighted Green identity for an actual normal divergence graph

The source is carried through the same full H1 pullback test as the
connection. Its actual weighted L3 representative is identified before
any compatibility or Lie-valued codomain restriction.
-/

namespace YangMillsUniqueness.Spatial.ParametricCoulombConnection
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph NonlinearCoulombData
open NonlinearCoulombConnection ParametricCoulombData
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

theorem flux_add (b d : Coefficient rank c r) (T S : Space rank c r) :
    flux c hr (b+d) T S = flux c hr b T S + flux c hr d T S := by
  apply Lp.ext
  filter_upwards [flux_ae c hr (b+d) T S,flux_ae c hr b T S,flux_ae c hr d T S,
    Lp.coeFn_add (flux c hr b T S) (flux c hr d T S),Lp.coeFn_add b d] with x hbd hb hd hs ha
  apply PiLp.ext
  intro i
  have hsi := congrArg (fun v : CoefficientFiber rank => v i) hs
  change (flux c hr b T S + flux c hr d T S) x i = flux c hr b T S x i + flux c hr d T S x i at hsi
  calc
    _ = value (ball c r) T x*(b+d) x i*value (ball c r) S x := hbd i
    _ = value (ball c r) T x*(b x i+d x i)*value (ball c r) S x := by rw [ha]; rfl
    _ = value (ball c r) T x*b x i*value (ball c r) S x +
        value (ball c r) T x*d x i*value (ball c r) S x := by rw [mul_add,add_mul]
    _ = _ := (congrArg₂ (· + ·) (hb i).symm (hd i).symm).trans hsi.symm

theorem pullTest_value_ae (T S : Space rank c r) (w : SobolevTraceLinear.Space rank c r) :
    SobolevTraceLinear.graphValue (pullTest c hr T S w) =ᵐ[domainMeasure (ball c r)] fun x =>
      MatrixFiber.transpose (value (ball c r) T x)*SobolevTraceLinear.graphValue w x*
        MatrixFiber.transpose (value (ball c r) S x) := by
  let W := ThirdSobolevH1Multiplier.transposeTest c w
  let P := ThirdSobolevH1Multiplier.leftProduct c hr S W
  let R := ThirdSobolevH1Multiplier.rightProduct c hr P T
  filter_upwards [ThirdSobolevH1Multiplier.transposeTest_value_ae c R,
    ThirdSobolevH1Multiplier.rightValue_ae c hr P T,
    ThirdSobolevH1Multiplier.leftValue_ae c hr S W,
    ThirdSobolevH1Multiplier.transposeTest_value_ae c w] with x hQ hR hP hW
  change SobolevTraceLinear.graphValue (pullTest c hr T S w) x =
    MatrixFiber.transpose (SobolevTraceLinear.graphValue R x) at hQ
  change SobolevTraceLinear.graphValue R x =
    SobolevTraceLinear.graphValue P x*value (ball c r) T x at hR
  change SobolevTraceLinear.graphValue P x =
    value (ball c r) S x*SobolevTraceLinear.graphValue W x at hP
  change SobolevTraceLinear.graphValue W x = MatrixFiber.transpose (SobolevTraceLinear.graphValue w x) at hW
  rw [hQ,hR,hP,hW]
  simp only [MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]
  simp only [mul_assoc]

theorem source_pairing (g : MatrixThree rank c r) (T S : Space rank c r)
    (w : SobolevTraceLinear.Space rank c r) :
    inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r)) g)
      (SobolevTraceLinear.graphValue (pullTest c hr T S w)) =
    inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r)) (sourceTerm c hr g T S))
      (SobolevTraceLinear.graphValue w) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) g,
    FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (sourceTerm c hr g T S),
    sourceTerm_ae c hr g T S,pullTest_value_ae c hr T S w] with x hg hs hp hQ
  rw [hg,hs,hp,hQ]
  exact inner_transposed_product _ _ _ _

theorem pairing (b : Coefficient rank c r) (g : MatrixThree rank c r)
    (hbg : ∀ w : SobolevTraceLinear.Space rank c r,
      inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball c r)) b)
        (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r)) g)
        (SobolevTraceLinear.graphValue w))
    (T S : Space rank c r) (w : SobolevTraceLinear.Space rank c r) :
    inner ℝ (flux c hr b T S) (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r))
        (coefficientTerm c hr b T S + sourceTerm c hr g T S))
        (SobolevTraceLinear.graphValue w) := by
  let Q := pullTest c hr T S w
  have hpoint : (fun x => inner ℝ (b x) (SobolevTraceLinear.graphGradient Q x)) =ᵐ[domainMeasure (ball c r)]
      fun x => inner ℝ (flux c hr b T S x) (SobolevTraceLinear.graphGradient w x) +
        inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r)) (coefficientTerm c hr b T S) x)
          (SobolevTraceLinear.graphValue w x) := by
    filter_upwards [pullTest_gradient_ae c hr T S w,flux_ae c hr b T S,
      FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (coefficientTerm c hr b T S),
      coefficientTerm_ae c hr b T S] with x hQ hflux hl hc
    dsimp only [Q]
    simp only [PiLp.inner_apply]
    simp_rw [hQ,inner_add_right,inner_transposed_product,hflux]
    rw [hl,hc,sum_inner]
    simp only [inner_add_left]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc (value (ball c r) T x) (b x i) (gradient (ball c r) S x i)]
    ring
  have he : inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball c r)) b)
      (SobolevTraceLinear.graphGradient Q) =
      inner ℝ (flux c hr b T S) (SobolevTraceLinear.graphGradient w) +
        inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r)) (coefficientTerm c hr b T S))
          (SobolevTraceLinear.graphValue w) := by
    rw [L2.inner_def,L2.inner_def,L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [FiniteMeasureLp.fourToTwo_ae (domainMeasure (ball c r)) b,hpoint] with x hb hx
    rw [hb]
    exact hx
  have hz := hbg Q
  rw [he,source_pairing c hr g T S w] at hz
  rw [map_add,inner_add_left]
  linarith

end
end YangMillsUniqueness.Spatial.ParametricCoulombConnection
