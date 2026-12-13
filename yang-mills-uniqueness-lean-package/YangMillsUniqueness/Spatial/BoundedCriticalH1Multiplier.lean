import YangMillsUniqueness.Spatial.ThirdSobolevH1Multiplier

/-!
# Actual bounded W1,4 fields multiply every full H1 test

Only a bounded value, an L4 genuine weak gradient and the actual weak
gradient equation are used. No W2,3 regularity of the multiplier is
assumed. This is the test calculus required for the original rough
gauge when physical connections vary.
-/

namespace YangMillsUniqueness.Spatial.BoundedCriticalH1Multiplier
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

structure Field (rank : ℕ) (c : Domain) (r : ℝ) where
  value : Lp (MatrixFiber rank) ∞ (domainMeasure (ball c r))
  gradient : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))
  weak_gradient : WeakGradient (ball c r) value gradient

abbrev Test (rank : ℕ) (c : Domain) (r : ℝ) := SobolevTraceLinear.Space rank c r
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def component (S : Field rank c r) (i : Fin 4) : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL 4 (domainMeasure (ball c r)) S.gradient

theorem component_ae (S : Field rank c r) (i : Fin 4) :
    component c S i =ᵐ[domainMeasure (ball c r)] fun x => S.gradient x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL S.gradient

def leftValue (S : Field rank c r) (w : Test rank c r) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  mulLp (domainMeasure (ball c r)) ∞ 2 2 S.value (SobolevTraceLinear.graphValue w)
def rightValue (w : Test rank c r) (S : Field rank c r) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  mulLp (domainMeasure (ball c r)) 2 ∞ 2 (SobolevTraceLinear.graphValue w) S.value

def leftDerivative (S : Field rank c r) (w : Test rank c r) (i : Fin 4) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  mulLp (domainMeasure (ball c r)) 4 4 2 (component c S i) (ThirdSobolevH1Multiplier.testFour c hr w) +
    mulLp (domainMeasure (ball c r)) ∞ 2 2 S.value (ThirdSobolevH1Multiplier.testComponent c w i)
def rightDerivative (w : Test rank c r) (S : Field rank c r) (i : Fin 4) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  mulLp (domainMeasure (ball c r)) 2 ∞ 2 (ThirdSobolevH1Multiplier.testComponent c w i) S.value +
    mulLp (domainMeasure (ball c r)) 4 4 2 (ThirdSobolevH1Multiplier.testFour c hr w) (component c S i)

def leftGradient (S : Field rank c r) (w : Test rank c r) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 (leftDerivative c hr S w)
def rightGradient (w : Test rank c r) (S : Field rank c r) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 (rightDerivative c hr w S)

theorem leftValue_ae (S : Field rank c r) (w : Test rank c r) :
    leftValue c S w =ᵐ[domainMeasure (ball c r)] fun x => S.value x*SobolevTraceLinear.graphValue w x :=
  mulLp_ae (domainMeasure (ball c r)) ∞ 2 2 S.value (SobolevTraceLinear.graphValue w)
theorem rightValue_ae (w : Test rank c r) (S : Field rank c r) :
    rightValue c w S =ᵐ[domainMeasure (ball c r)] fun x => SobolevTraceLinear.graphValue w x*S.value x :=
  mulLp_ae (domainMeasure (ball c r)) 2 ∞ 2 (SobolevTraceLinear.graphValue w) S.value

theorem leftDerivative_ae (S : Field rank c r) (w : Test rank c r) (i : Fin 4) :
    leftDerivative c hr S w i =ᵐ[domainMeasure (ball c r)] fun x =>
      S.gradient x i*SobolevTraceLinear.graphValue w x+S.value x*SobolevTraceLinear.graphGradient w x i := by
  filter_upwards [Lp.coeFn_add
      (mulLp (domainMeasure (ball c r)) 4 4 2 (component c S i) (ThirdSobolevH1Multiplier.testFour c hr w))
      (mulLp (domainMeasure (ball c r)) ∞ 2 2 S.value (ThirdSobolevH1Multiplier.testComponent c w i)),
    mulLp_ae (domainMeasure (ball c r)) 4 4 2 (component c S i) (ThirdSobolevH1Multiplier.testFour c hr w),
    mulLp_ae (domainMeasure (ball c r)) ∞ 2 2 S.value (ThirdSobolevH1Multiplier.testComponent c w i),
    component_ae c S i,ThirdSobolevH1Multiplier.testFour_ae c hr w,
    ThirdSobolevH1Multiplier.testComponent_ae c w i] with x ha hb hc hd he hf
  unfold leftDerivative
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb,hc,hd,he,hf]

theorem rightDerivative_ae (w : Test rank c r) (S : Field rank c r) (i : Fin 4) :
    rightDerivative c hr w S i =ᵐ[domainMeasure (ball c r)] fun x =>
      SobolevTraceLinear.graphGradient w x i*S.value x+SobolevTraceLinear.graphValue w x*S.gradient x i := by
  filter_upwards [Lp.coeFn_add
      (mulLp (domainMeasure (ball c r)) 2 ∞ 2 (ThirdSobolevH1Multiplier.testComponent c w i) S.value)
      (mulLp (domainMeasure (ball c r)) 4 4 2 (ThirdSobolevH1Multiplier.testFour c hr w) (component c S i)),
    mulLp_ae (domainMeasure (ball c r)) 2 ∞ 2 (ThirdSobolevH1Multiplier.testComponent c w i) S.value,
    mulLp_ae (domainMeasure (ball c r)) 4 4 2 (ThirdSobolevH1Multiplier.testFour c hr w) (component c S i),
    component_ae c S i,ThirdSobolevH1Multiplier.testFour_ae c hr w,
    ThirdSobolevH1Multiplier.testComponent_ae c w i] with x ha hb hc hd he hf
  unfold rightDerivative
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb,hc,hd,he,hf]

theorem leftGradient_ae (S : Field rank c r) (w : Test rank c r) :
    leftGradient c hr S w =ᵐ[domainMeasure (ball c r)]
      ThirdSobolevProductWeakCalculus.rawGradient S.value (SobolevTraceLinear.graphValue w)
        S.gradient (SobolevTraceLinear.graphGradient w) := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 (leftDerivative c hr S w),
    ae_all_iff.mpr (leftDerivative_ae c hr S w)] with x ha hb
  exact ha.trans (PiLp.ext hb)
theorem rightGradient_ae (w : Test rank c r) (S : Field rank c r) :
    rightGradient c hr w S =ᵐ[domainMeasure (ball c r)]
      ThirdSobolevProductWeakCalculus.rawGradient (SobolevTraceLinear.graphValue w) S.value
        (SobolevTraceLinear.graphGradient w) S.gradient := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 (rightDerivative c hr w S),
    ae_all_iff.mpr (rightDerivative_ae c hr w S)] with x ha hb
  exact ha.trans (PiLp.ext hb)

def leftProduct (S : Field rank c r) (w : Test rank c r) : Test rank c r :=
  ⟨toLp 2 (leftValue c S w,leftGradient c hr S w), (WeakSobolevClosed.mem_weakGraph_iff _ _).mpr (by
    apply SmoothWeakGradient.weakGradient_congr
      (ThirdSobolevProductWeakCalculus.weakGradient_mul hr _ _ _ _
        ((Lp.memLp S.value).mono_exponent le_top) ((Lp.memLp S.gradient).mono_exponent (by norm_num))
        (Lp.memLp (SobolevTraceLinear.graphValue w)) (Lp.memLp (SobolevTraceLinear.graphGradient w))
        S.weak_gradient (SobolevTraceLinear.weak_gradient w))
      (leftValue_ae c S w).symm (leftGradient_ae c hr S w).symm)⟩
def rightProduct (w : Test rank c r) (S : Field rank c r) : Test rank c r :=
  ⟨toLp 2 (rightValue c w S,rightGradient c hr w S), (WeakSobolevClosed.mem_weakGraph_iff _ _).mpr (by
    apply SmoothWeakGradient.weakGradient_congr
      (ThirdSobolevProductWeakCalculus.weakGradient_mul hr _ _ _ _
        (Lp.memLp (SobolevTraceLinear.graphValue w)) (Lp.memLp (SobolevTraceLinear.graphGradient w))
        ((Lp.memLp S.value).mono_exponent le_top) ((Lp.memLp S.gradient).mono_exponent (by norm_num))
        (SobolevTraceLinear.weak_gradient w) S.weak_gradient)
      (rightValue_ae c w S).symm (rightGradient_ae c hr w S).symm)⟩

end
end YangMillsUniqueness.Spatial.BoundedCriticalH1Multiplier
