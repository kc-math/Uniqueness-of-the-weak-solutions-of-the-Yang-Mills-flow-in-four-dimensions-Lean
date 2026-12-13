import YangMillsUniqueness.Spatial.BoundedCriticalGaugeField
import YangMillsUniqueness.Analysis.FiniteMeasureTop

/-!
# Actual products and smooth realizations of bounded W1,4 fields

The product has its literal bounded matrix value and its L4 weak product
gradient. Smooth C1 matrix fields supply such data on every finite ball.
Faithful lowering retains both fields in the actual H1 weak graph.
-/

namespace YangMillsUniqueness.Spatial.BoundedCriticalFieldAlgebra
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BoundedCriticalH1Multiplier ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ}

def productValue (T S : Field rank c r) : Lp (MatrixFiber rank) ∞ (domainMeasure (ball c r)) :=
  mulLp (domainMeasure (ball c r)) ∞ ∞ ∞ T.value S.value

def productDerivative (T S : Field rank c r) (i : Fin 4) :
    Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  mulLp (domainMeasure (ball c r)) 4 ∞ 4 (component c T i) S.value +
    mulLp (domainMeasure (ball c r)) ∞ 4 4 T.value (component c S i)

def productGradient (T S : Field rank c r) : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball c r)) 4 (productDerivative c T S)

theorem productValue_ae (T S : Field rank c r) :
    productValue c T S =ᵐ[domainMeasure (ball c r)] fun x => T.value x*S.value x :=
  mulLp_ae (domainMeasure (ball c r)) ∞ ∞ ∞ T.value S.value

theorem productDerivative_ae (T S : Field rank c r) (i : Fin 4) :
    productDerivative c T S i =ᵐ[domainMeasure (ball c r)] fun x =>
      T.gradient x i*S.value x+T.value x*S.gradient x i := by
  filter_upwards [Lp.coeFn_add
      (mulLp (domainMeasure (ball c r)) 4 ∞ 4 (component c T i) S.value)
      (mulLp (domainMeasure (ball c r)) ∞ 4 4 T.value (component c S i)),
    mulLp_ae (domainMeasure (ball c r)) 4 ∞ 4 (component c T i) S.value,
    mulLp_ae (domainMeasure (ball c r)) ∞ 4 4 T.value (component c S i),
    component_ae c T i,component_ae c S i] with x ha hl hr hT hS
  exact ha.trans (congrArg₂ (· + ·) (hl.trans (congrArg (· * S.value x) hT))
    (hr.trans (congrArg (T.value x * ·) hS)))

theorem productGradient_ae (T S : Field rank c r) :
    productGradient c T S =ᵐ[domainMeasure (ball c r)]
      ThirdSobolevProductWeakCalculus.rawGradient T.value S.value T.gradient S.gradient := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 4 (productDerivative c T S),
    ae_all_iff.mpr (productDerivative_ae c T S)] with x ha hi
  exact ha.trans (PiLp.ext hi)

def product (hr : 0 < r) (T S : Field rank c r) : Field rank c r where
  value := productValue c T S
  gradient := productGradient c T S
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (ThirdSobolevProductWeakCalculus.weakGradient_mul hr _ _ _ _
      ((Lp.memLp T.value).mono_exponent le_top) ((Lp.memLp T.gradient).mono_exponent (by norm_num))
      ((Lp.memLp S.value).mono_exponent le_top) ((Lp.memLp S.gradient).mono_exponent (by norm_num))
      T.weak_gradient S.weak_gradient)
    (productValue_ae c T S).symm (productGradient_ae c T S).symm

theorem product_value_ae (hr : 0 < r) (T S : Field rank c r) :
    (product c hr T S).value =ᵐ[domainMeasure (ball c r)] fun x => T.value x*S.value x := productValue_ae c T S

theorem product_gradient_ae (hr : 0 < r) (T S : Field rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      (product c hr T S).gradient x i=T.gradient x i*S.value x+T.value x*S.gradient x i := by
  filter_upwards [productGradient_ae c T S] with x hx
  exact PiLp.ext_iff.mp hx

theorem continuous_memLp (p : ℝ≥0∞) {V : Type*} [NormedAddCommGroup V]
    {f : Domain → V} (hf : Continuous f) : MemLp f p (domainMeasure (ball c r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) p).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

def ofSmooth (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) : Field rank c r where
  value := (continuous_memLp c ∞ hf.continuous).toLp f
  gradient := (continuous_memLp c 4 (BallPoincare.continuous_coordinateGradient hf)).toLp (BallPoincare.coordinateGradient f)
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient hf _)
    (MemLp.coeFn_toLp _).symm (MemLp.coeFn_toLp _).symm

theorem ofSmooth_value_ae (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    (ofSmooth (r := r) c f hf).value =ᵐ[domainMeasure (ball c r)] f :=
  (continuous_memLp c ∞ hf.continuous).coeFn_toLp

theorem ofSmooth_gradient_ae (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    (ofSmooth (r := r) c f hf).gradient =ᵐ[domainMeasure (ball c r)] BallPoincare.coordinateGradient f :=
  (continuous_memLp c 4 (BallPoincare.continuous_coordinateGradient hf)).coeFn_toLp

def valueTwo (S : Field rank c r) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  FiniteMeasureTop.lower (domainMeasure (ball c r)) 2 S.value
def gradientTwo (S : Field rank c r) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  FiniteMeasureLp.fourToTwo (domainMeasure (ball c r)) S.gradient

theorem valueTwo_ae (S : Field rank c r) : valueTwo c S =ᵐ[domainMeasure (ball c r)] S.value :=
  FiniteMeasureTop.lower_ae _ _ _
theorem gradientTwo_ae (S : Field rank c r) : gradientTwo c S =ᵐ[domainMeasure (ball c r)] S.gradient :=
  FiniteMeasureLp.fourToTwo_ae _ _

theorem weak_gradient_two (S : Field rank c r) : WeakGradient (ball c r) (valueTwo c S) (gradientTwo c S) :=
  SmoothWeakGradient.weakGradient_congr S.weak_gradient (valueTwo_ae c S).symm (gradientTwo_ae c S).symm

end
end YangMillsUniqueness.Spatial.BoundedCriticalFieldAlgebra
