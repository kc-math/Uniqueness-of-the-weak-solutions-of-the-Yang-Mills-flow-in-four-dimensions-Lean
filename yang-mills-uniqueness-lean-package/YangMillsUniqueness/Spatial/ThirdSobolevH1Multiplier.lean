import YangMillsUniqueness.Spatial.ThirdSobolevBounded
import YangMillsUniqueness.Spatial.ThirdSobolevProductDataLp
import YangMillsUniqueness.Spatial.ThirdSobolevProductWeakCalculus
import YangMillsUniqueness.Spatial.SobolevTraceLinear
import YangMillsUniqueness.Spatial.WeakBallCritical
import YangMillsUniqueness.Spatial.ProjectedWeakNeumann

/-!
# Genuine W2,3 multipliers of full H1 test fields

The bounded value and L4 first derivatives of a W2,3 field multiply every
actual H1 field into H1. Both noncommutative orders are constructed with
their actual L2 derivative classes. The genuine H1-to-L1 product theorem
identifies those stronger classes, including for boundary tests.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevH1Multiplier
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev Strong (rank : ℕ) (c : Domain) (r : ℝ) := ThirdSobolevGraph.Space (rank := rank) (ball c r)
abbrev Test (rank : ℕ) (c : Domain) (r : ℝ) := SobolevTraceLinear.Space rank c r

def componentFour (z : Strong rank c r) (i : Fin 4) : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  ((Lp.memLp (ThirdSobolevDrift.componentTwelve c hr i z)).mono_exponent
    (by norm_num : (4 : ℝ≥0∞) ≤ 12)).toLp (ThirdSobolevDrift.componentTwelve c hr i z)

theorem componentFour_ae (z : Strong rank c r) (i : Fin 4) :
    componentFour c hr z i =ᵐ[domainMeasure (ball c r)] fun x => gradient (ball c r) z x i :=
  (MemLp.coeFn_toLp _).trans (ThirdSobolevDrift.componentTwelve_gradient_ae c hr i z)

def testFour (w : Test rank c r) : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  WeakBallCritical.valueFour c hr (SobolevTraceLinear.graphValue w) (SobolevTraceLinear.graphGradient w)
    (SobolevTraceLinear.weak_gradient w)

theorem testFour_ae (w : Test rank c r) :
    testFour c hr w =ᵐ[domainMeasure (ball c r)] SobolevTraceLinear.graphValue w :=
  WeakBallCritical.valueFour_ae c hr _ _ _

def testComponent (w : Test rank c r) (i : Fin 4) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  WeakSobolevClosed.coefficientProjection (ball c r) i (SobolevTraceLinear.graphGradient w)

theorem testComponent_ae (w : Test rank c r) (i : Fin 4) :
    testComponent c w i =ᵐ[domainMeasure (ball c r)] fun x => SobolevTraceLinear.graphGradient w x i :=
  WeakSobolevClosed.coefficientProjection_ae _ _ _

def leftValue (z : Strong rank c r) (w : Test rank c r) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) ∞ 2 2
    (ThirdSobolevBounded.valueInfinityL c hr z) (SobolevTraceLinear.graphValue w)

def rightValue (w : Test rank c r) (z : Strong rank c r) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) 2 ∞ 2
    (SobolevTraceLinear.graphValue w) (ThirdSobolevBounded.valueInfinityL c hr z)

def leftDerivative (z : Strong rank c r) (w : Test rank c r) (i : Fin 4) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) 4 4 2 (componentFour c hr z i) (testFour c hr w) +
    ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) ∞ 2 2
      (ThirdSobolevBounded.valueInfinityL c hr z) (testComponent c w i)

def rightDerivative (w : Test rank c r) (z : Strong rank c r) (i : Fin 4) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) 2 ∞ 2
    (testComponent c w i) (ThirdSobolevBounded.valueInfinityL c hr z) +
      ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) 4 4 2 (testFour c hr w) (componentFour c hr z i)

def leftGradient (z : Strong rank c r) (w : Test rank c r) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 (leftDerivative c hr z w)
def rightGradient (w : Test rank c r) (z : Strong rank c r) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 (rightDerivative c hr w z)

theorem leftValue_ae (z : Strong rank c r) (w : Test rank c r) :
    leftValue c hr z w =ᵐ[domainMeasure (ball c r)] fun x => value (ball c r) z x * SobolevTraceLinear.graphValue w x := by
  filter_upwards [ThirdSobolevProductDataLp.mulLp_ae (domainMeasure (ball c r)) ∞ 2 2
    (ThirdSobolevBounded.valueInfinityL c hr z) (SobolevTraceLinear.graphValue w),
    ThirdSobolevBounded.valueInfinityL_ae c hr z] with x hp hz
  exact hp.trans (congrArg (fun v => v * SobolevTraceLinear.graphValue w x) hz)

theorem rightValue_ae (w : Test rank c r) (z : Strong rank c r) :
    rightValue c hr w z =ᵐ[domainMeasure (ball c r)] fun x => SobolevTraceLinear.graphValue w x * value (ball c r) z x := by
  filter_upwards [ThirdSobolevProductDataLp.mulLp_ae (domainMeasure (ball c r)) 2 ∞ 2
    (SobolevTraceLinear.graphValue w) (ThirdSobolevBounded.valueInfinityL c hr z),
    ThirdSobolevBounded.valueInfinityL_ae c hr z] with x hp hz
  exact hp.trans (congrArg (fun v => SobolevTraceLinear.graphValue w x * v) hz)

theorem leftDerivative_ae (z : Strong rank c r) (w : Test rank c r) (i : Fin 4) :
    leftDerivative c hr z w i =ᵐ[domainMeasure (ball c r)] fun x =>
      gradient (ball c r) z x i * SobolevTraceLinear.graphValue w x +
        value (ball c r) z x * SobolevTraceLinear.graphGradient w x i := by
  filter_upwards [Lp.coeFn_add
      (ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) 4 4 2 (componentFour c hr z i) (testFour c hr w))
      (ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) ∞ 2 2 (ThirdSobolevBounded.valueInfinityL c hr z) (testComponent c w i)),
    ThirdSobolevProductDataLp.mulLp_ae (domainMeasure (ball c r)) 4 4 2 (componentFour c hr z i) (testFour c hr w),
    ThirdSobolevProductDataLp.mulLp_ae (domainMeasure (ball c r)) ∞ 2 2 (ThirdSobolevBounded.valueInfinityL c hr z) (testComponent c w i),
    componentFour_ae c hr z i,testFour_ae c hr w,ThirdSobolevBounded.valueInfinityL_ae c hr z,testComponent_ae c w i]
    with x ha hb hc hd he hf hg
  unfold leftDerivative
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb,hc,hd,he,hf,hg]

theorem rightDerivative_ae (w : Test rank c r) (z : Strong rank c r) (i : Fin 4) :
    rightDerivative c hr w z i =ᵐ[domainMeasure (ball c r)] fun x =>
      SobolevTraceLinear.graphGradient w x i * value (ball c r) z x +
        SobolevTraceLinear.graphValue w x * gradient (ball c r) z x i := by
  filter_upwards [Lp.coeFn_add
      (ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) 2 ∞ 2 (testComponent c w i) (ThirdSobolevBounded.valueInfinityL c hr z))
      (ThirdSobolevProductDataLp.mulLp (domainMeasure (ball c r)) 4 4 2 (testFour c hr w) (componentFour c hr z i)),
    ThirdSobolevProductDataLp.mulLp_ae (domainMeasure (ball c r)) 2 ∞ 2 (testComponent c w i) (ThirdSobolevBounded.valueInfinityL c hr z),
    ThirdSobolevProductDataLp.mulLp_ae (domainMeasure (ball c r)) 4 4 2 (testFour c hr w) (componentFour c hr z i),
    componentFour_ae c hr z i,testFour_ae c hr w,ThirdSobolevBounded.valueInfinityL_ae c hr z,testComponent_ae c w i]
    with x ha hb hc hd he hf hg
  unfold rightDerivative
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb,hc,hd,he,hf,hg]

theorem leftGradient_ae (z : Strong rank c r) (w : Test rank c r) :
    leftGradient c hr z w =ᵐ[domainMeasure (ball c r)] fun x =>
      ThirdSobolevProductWeakCalculus.rawGradient (value (ball c r) z) (SobolevTraceLinear.graphValue w)
        (gradient (ball c r) z) (SobolevTraceLinear.graphGradient w) x := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 (leftDerivative c hr z w),
    ae_all_iff.mpr (leftDerivative_ae c hr z w)] with x ha hb
  exact ha.trans (PiLp.ext hb)

theorem rightGradient_ae (w : Test rank c r) (z : Strong rank c r) :
    rightGradient c hr w z =ᵐ[domainMeasure (ball c r)] fun x =>
      ThirdSobolevProductWeakCalculus.rawGradient (SobolevTraceLinear.graphValue w) (value (ball c r) z)
        (SobolevTraceLinear.graphGradient w) (gradient (ball c r) z) x := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 (rightDerivative c hr w z),
    ae_all_iff.mpr (rightDerivative_ae c hr w z)] with x ha hb
  exact ha.trans (PiLp.ext hb)

def leftProduct (z : Strong rank c r) (w : Test rank c r) : Test rank c r :=
  ⟨toLp 2 (leftValue c hr z w,leftGradient c hr z w), (WeakSobolevClosed.mem_weakGraph_iff _ _).mpr (by
    apply SmoothWeakGradient.weakGradient_congr
      (ThirdSobolevProductWeakCalculus.weakGradient_mul hr _ _ _ _
        (ThirdSobolevProductWeakCalculus.memLp_value_two z) (ThirdSobolevProductWeakCalculus.memLp_gradient_two z)
        (Lp.memLp (SobolevTraceLinear.graphValue w)) (Lp.memLp (SobolevTraceLinear.graphGradient w))
        (weak_gradient _ z) (SobolevTraceLinear.weak_gradient w))
      (leftValue_ae c hr z w).symm (leftGradient_ae c hr z w).symm)⟩

def rightProduct (w : Test rank c r) (z : Strong rank c r) : Test rank c r :=
  ⟨toLp 2 (rightValue c hr w z,rightGradient c hr w z), (WeakSobolevClosed.mem_weakGraph_iff _ _).mpr (by
    apply SmoothWeakGradient.weakGradient_congr
      (ThirdSobolevProductWeakCalculus.weakGradient_mul hr _ _ _ _
        (Lp.memLp (SobolevTraceLinear.graphValue w)) (Lp.memLp (SobolevTraceLinear.graphGradient w))
        (ThirdSobolevProductWeakCalculus.memLp_value_two z) (ThirdSobolevProductWeakCalculus.memLp_gradient_two z)
        (SobolevTraceLinear.weak_gradient w) (weak_gradient _ z))
      (rightValue_ae c hr w z).symm (rightGradient_ae c hr w z).symm)⟩

def transposeTest (w : Test rank c r) : Test rank c r :=
  ⟨toLp 2 (MatrixFiber.transposeL.compLpL 2 (domainMeasure (ball c r)) (SobolevTraceLinear.graphValue w),
      (mapCoefficientsCLM MatrixFiber.transposeL).compLpL 2 (domainMeasure (ball c r)) (SobolevTraceLinear.graphGradient w)),
    (WeakSobolevClosed.mem_weakGraph_iff _ _).mpr
      (ProjectedWeakNeumann.weakGradient_mapLp _ MatrixFiber.transposeL _ _ (SobolevTraceLinear.weak_gradient w))⟩

theorem transposeTest_value_ae (w : Test rank c r) :
    SobolevTraceLinear.graphValue (transposeTest c w) =ᵐ[domainMeasure (ball c r)]
      fun x => MatrixFiber.transpose (SobolevTraceLinear.graphValue w x) :=
  MatrixFiber.transposeL.coeFn_compLpL _

theorem transposeTest_gradient_ae (w : Test rank c r) :
    SobolevTraceLinear.graphGradient (transposeTest c w) =ᵐ[domainMeasure (ball c r)]
      fun x => mapCoefficients MatrixFiber.transposeL (SobolevTraceLinear.graphGradient w x) :=
  (mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL _

end
end YangMillsUniqueness.Spatial.ThirdSobolevH1Multiplier
