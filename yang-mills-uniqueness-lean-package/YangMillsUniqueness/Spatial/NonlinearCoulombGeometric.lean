import YangMillsUniqueness.Spatial.NonlinearCoulombConnection
import YangMillsUniqueness.Spatial.ThirdNeumannOperator

/-!
# Genuine weighted Green identities for both geometric gauge products

The actual H1 tests T-transpose*w and w*T-transpose identify the strong
L3 expressions for div(T dS) and div(dS T), retaining their actual boundary
pairings. Zero canonical normal trace of S removes those pairings.
-/

namespace YangMillsUniqueness.Spatial.NonlinearCoulombGeometric
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph NonlinearCoulombData ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)
abbrev Strong (rank : ℕ) (r : ℝ) := ThirdNeumannOperator.Graph rank r
abbrev Test (rank : ℕ) (r : ℝ) := SobolevTraceLinear.Space rank (0 : Domain) r
abbrev ValueTwo (rank : ℕ) (r : ℝ) := Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) r))

theorem inner_sum_integral (μ : Measure Domain)
    (a b : Lp (CoefficientFiber rank) 2 μ) (f g : Lp (MatrixFiber rank) 2 μ) :
    inner ℝ a b+inner ℝ f g = ∫ x, inner ℝ (a x) (b x)+inner ℝ (f x) (g x) ∂μ := by
  rw [L2.inner_def,L2.inner_def,integral_add (L2.integrable_inner a b) (L2.integrable_inner f g)]

def leftComponent (T S : Strong rank r) (i : Fin 4) : ValueTwo rank r :=
  mulLp (domainMeasure (ball (0 : Domain) r)) ∞ 2 2 (ThirdSobolevBounded.valueInfinityL 0 hr T)
    (ThirdNeumannOperator.derivativeValueTwo i S)
def rightComponent (S T : Strong rank r) (i : Fin 4) : ValueTwo rank r :=
  mulLp (domainMeasure (ball (0 : Domain) r)) 2 ∞ 2 (ThirdNeumannOperator.derivativeValueTwo i S)
    (ThirdSobolevBounded.valueInfinityL 0 hr T)
def leftFlux (T S : Strong rank r) := HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 (leftComponent hr T S)
def rightFlux (S T : Strong rank r) := HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 (rightComponent hr S T)

theorem derivativeValueTwo_ae (S : Strong rank r) (i : Fin 4) :
    ThirdNeumannOperator.derivativeValueTwo i S =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => gradient (ball (0 : Domain) r) S x i :=
  (FiniteMeasureThree.lower_ae _ _).trans (component_ae _ _ _)

theorem leftFlux_ae (T S : Strong rank r) : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
    leftFlux hr T S x i = value (ball (0 : Domain) r) T x*gradient (ball (0 : Domain) r) S x i := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball (0 : Domain) r)) 2 (leftComponent hr T S),
    ae_all_iff.mpr (fun i => mulLp_ae (domainMeasure (ball (0 : Domain) r)) ∞ 2 2
      (ThirdSobolevBounded.valueInfinityL 0 hr T) (ThirdNeumannOperator.derivativeValueTwo i S)),
    ThirdSobolevBounded.valueInfinityL_ae 0 hr T,ae_all_iff.mpr (derivativeValueTwo_ae S)] with x ha hm hT hD
  intro i
  exact congrArg (fun v : CoefficientFiber rank => v i) ha |>.trans ((hm i).trans (congrArg₂ (· * ·) hT (hD i)))

theorem rightFlux_ae (S T : Strong rank r) : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
    rightFlux hr S T x i = gradient (ball (0 : Domain) r) S x i*value (ball (0 : Domain) r) T x := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball (0 : Domain) r)) 2 (rightComponent hr S T),
    ae_all_iff.mpr (fun i => mulLp_ae (domainMeasure (ball (0 : Domain) r)) 2 ∞ 2
      (ThirdNeumannOperator.derivativeValueTwo i S) (ThirdSobolevBounded.valueInfinityL 0 hr T)),
    ThirdSobolevBounded.valueInfinityL_ae 0 hr T,ae_all_iff.mpr (derivativeValueTwo_ae S)] with x ha hm hT hD
  intro i
  exact congrArg (fun v : CoefficientFiber rank => v i) ha |>.trans ((hm i).trans (congrArg₂ (· * ·) (hD i) hT))

def leftSource (T S : Strong rank r) : MatrixThree rank 0 r := expansion (rank := rank) 0 hr 0 T S

theorem leftSource_ae (T S : Strong rank r) :
    leftSource hr T S =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => ∑ i : Fin 4,
      (gradient (ball (0 : Domain) r) T x i*gradient (ball (0 : Domain) r) S x i +
        value (ball (0 : Domain) r) T x*hessian (ball (0 : Domain) r) S x i i) := by
  filter_upwards [expansion_ae 0 hr (0 : Coefficient rank 0 r) T S,
    Lp.coeFn_zero (E := CoefficientFiber rank) (p := (4 : ℝ≥0∞)) (μ := domainMeasure (ball (0 : Domain) r))] with x he h0
  change expansion (rank := rank) 0 hr 0 T S x = _
  rw [he,h0]
  simp only [Pi.zero_apply,PiLp.zero_apply,mul_zero,zero_mul,zero_add]

def rightEntry (S T : Strong rank r) (i : Fin 4) : MatrixThree rank 0 r :=
  mulLp (domainMeasure (ball (0 : Domain) r)) 3 ∞ 3
      (ThirdSobolevProductData.hessianComponent 0 i i S) (ThirdSobolevBounded.valueInfinityL 0 hr T) +
    mulLp (domainMeasure (ball (0 : Domain) r)) 6 6 3
      (ThirdSobolevProductData.componentSix 0 hr i S) (ThirdSobolevProductData.componentSix 0 hr i T)
def rightSource (S T : Strong rank r) : MatrixThree rank 0 r := ∑ i : Fin 4, rightEntry hr S T i

theorem rightEntry_ae (S T : Strong rank r) (i : Fin 4) : rightEntry hr S T i =ᵐ[domainMeasure (ball (0 : Domain) r)]
    fun x => hessian (ball (0 : Domain) r) S x i i*value (ball (0 : Domain) r) T x +
      gradient (ball (0 : Domain) r) S x i*gradient (ball (0 : Domain) r) T x i := by
  filter_upwards [Lp.coeFn_add
      (mulLp (domainMeasure (ball (0 : Domain) r)) 3 ∞ 3 (ThirdSobolevProductData.hessianComponent 0 i i S) (ThirdSobolevBounded.valueInfinityL 0 hr T))
      (mulLp (domainMeasure (ball (0 : Domain) r)) 6 6 3 (ThirdSobolevProductData.componentSix 0 hr i S) (ThirdSobolevProductData.componentSix 0 hr i T)),
    mulLp_ae (domainMeasure (ball (0 : Domain) r)) 3 ∞ 3 (ThirdSobolevProductData.hessianComponent 0 i i S) (ThirdSobolevBounded.valueInfinityL 0 hr T),
    mulLp_ae (domainMeasure (ball (0 : Domain) r)) 6 6 3 (ThirdSobolevProductData.componentSix 0 hr i S) (ThirdSobolevProductData.componentSix 0 hr i T),
    ThirdSobolevProductData.hessianComponent_ae 0 i i S,ThirdSobolevBounded.valueInfinityL_ae 0 hr T,
    ThirdSobolevProductData.componentSix_ae 0 hr i S,ThirdSobolevProductData.componentSix_ae 0 hr i T]
      with x hsum hH hD hs ht hds hdt
  change (_+_ : MatrixThree rank 0 r) x = _
  exact hsum.trans (congrArg₂ (· + ·) (hH.trans (congrArg₂ (· * ·) hs ht)) (hD.trans (congrArg₂ (· * ·) hds hdt)))

theorem rightSource_ae (S T : Strong rank r) : rightSource hr S T =ᵐ[domainMeasure (ball (0 : Domain) r)]
    fun x => ∑ i : Fin 4, (hessian (ball (0 : Domain) r) S x i i*value (ball (0 : Domain) r) T x +
      gradient (ball (0 : Domain) r) S x i*gradient (ball (0 : Domain) r) T x i) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball (0 : Domain) r)) 3 Finset.univ (rightEntry hr S T),
    ae_all_iff.mpr (rightEntry_ae hr S T)] with x hs hi
  exact hs.trans (Finset.sum_congr rfl fun i _ => hi i)

def leftTest (T : Strong rank r) (w : Test rank r) : Test rank r :=
  ThirdSobolevH1Multiplier.transposeTest 0 (ThirdSobolevH1Multiplier.rightProduct 0 hr
    (ThirdSobolevH1Multiplier.transposeTest 0 w) T)
def rightTest (T : Strong rank r) (w : Test rank r) : Test rank r :=
  ThirdSobolevH1Multiplier.transposeTest 0 (ThirdSobolevH1Multiplier.leftProduct 0 hr T
    (ThirdSobolevH1Multiplier.transposeTest 0 w))

theorem leftTest_value_ae (T : Strong rank r) (w : Test rank r) :
    SobolevTraceLinear.graphValue (leftTest hr T w) =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => MatrixFiber.transpose (value (ball (0 : Domain) r) T x)*SobolevTraceLinear.graphValue w x := by
  filter_upwards [ThirdSobolevH1Multiplier.transposeTest_value_ae 0
      (ThirdSobolevH1Multiplier.rightProduct 0 hr (ThirdSobolevH1Multiplier.transposeTest 0 w) T),
    ThirdSobolevH1Multiplier.rightValue_ae 0 hr (ThirdSobolevH1Multiplier.transposeTest 0 w) T,
    ThirdSobolevH1Multiplier.transposeTest_value_ae 0 w] with x h1 h2 h3
  change SobolevTraceLinear.graphValue (leftTest hr T w) x = MatrixFiber.transpose
    (ThirdSobolevH1Multiplier.rightValue 0 hr (ThirdSobolevH1Multiplier.transposeTest 0 w) T x) at h1
  rw [h1,h2,h3,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]

theorem rightTest_value_ae (T : Strong rank r) (w : Test rank r) :
    SobolevTraceLinear.graphValue (rightTest hr T w) =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => SobolevTraceLinear.graphValue w x*MatrixFiber.transpose (value (ball (0 : Domain) r) T x) := by
  filter_upwards [ThirdSobolevH1Multiplier.transposeTest_value_ae 0
      (ThirdSobolevH1Multiplier.leftProduct 0 hr T (ThirdSobolevH1Multiplier.transposeTest 0 w)),
    ThirdSobolevH1Multiplier.leftValue_ae 0 hr T (ThirdSobolevH1Multiplier.transposeTest 0 w),
    ThirdSobolevH1Multiplier.transposeTest_value_ae 0 w] with x h1 h2 h3
  change SobolevTraceLinear.graphValue (rightTest hr T w) x = MatrixFiber.transpose
    (ThirdSobolevH1Multiplier.leftValue 0 hr T (ThirdSobolevH1Multiplier.transposeTest 0 w) x) at h1
  rw [h1,h2,h3,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]

theorem leftTest_gradient_ae (T : Strong rank r) (w : Test rank r) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
      SobolevTraceLinear.graphGradient (leftTest hr T w) x i =
        MatrixFiber.transpose (gradient (ball (0 : Domain) r) T x i)*SobolevTraceLinear.graphValue w x +
          MatrixFiber.transpose (value (ball (0 : Domain) r) T x)*SobolevTraceLinear.graphGradient w x i := by
  filter_upwards [ThirdSobolevH1Multiplier.transposeTest_gradient_ae 0
      (ThirdSobolevH1Multiplier.rightProduct 0 hr (ThirdSobolevH1Multiplier.transposeTest 0 w) T),
    ThirdSobolevH1Multiplier.rightGradient_ae 0 hr (ThirdSobolevH1Multiplier.transposeTest 0 w) T,
    ThirdSobolevH1Multiplier.transposeTest_value_ae 0 w,
    ThirdSobolevH1Multiplier.transposeTest_gradient_ae 0 w] with x h1 h2 h3 h4
  intro i
  have h1i := congrArg (fun v : CoefficientFiber rank => v i) h1
  have h2i := congrArg (fun v : CoefficientFiber rank => v i) h2
  have h4i := congrArg (fun v : CoefficientFiber rank => v i) h4
  change SobolevTraceLinear.graphGradient (leftTest hr T w) x i = MatrixFiber.transpose
    (ThirdSobolevH1Multiplier.rightGradient 0 hr (ThirdSobolevH1Multiplier.transposeTest 0 w) T x i) at h1i
  change ThirdSobolevH1Multiplier.rightGradient 0 hr (ThirdSobolevH1Multiplier.transposeTest 0 w) T x i =
    SobolevTraceLinear.graphGradient (ThirdSobolevH1Multiplier.transposeTest 0 w) x i*value (ball (0 : Domain) r) T x +
      SobolevTraceLinear.graphValue (ThirdSobolevH1Multiplier.transposeTest 0 w) x*gradient (ball (0 : Domain) r) T x i at h2i
  change SobolevTraceLinear.graphGradient (ThirdSobolevH1Multiplier.transposeTest 0 w) x i =
    MatrixFiber.transpose (SobolevTraceLinear.graphGradient w x i) at h4i
  rw [h1i,h2i,h3,h4i]
  simp only [MatrixFiber.transpose_add,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]
  abel

theorem rightTest_gradient_ae (T : Strong rank r) (w : Test rank r) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
      SobolevTraceLinear.graphGradient (rightTest hr T w) x i =
        SobolevTraceLinear.graphGradient w x i*MatrixFiber.transpose (value (ball (0 : Domain) r) T x) +
          SobolevTraceLinear.graphValue w x*MatrixFiber.transpose (gradient (ball (0 : Domain) r) T x i) := by
  filter_upwards [ThirdSobolevH1Multiplier.transposeTest_gradient_ae 0
      (ThirdSobolevH1Multiplier.leftProduct 0 hr T (ThirdSobolevH1Multiplier.transposeTest 0 w)),
    ThirdSobolevH1Multiplier.leftGradient_ae 0 hr T (ThirdSobolevH1Multiplier.transposeTest 0 w),
    ThirdSobolevH1Multiplier.transposeTest_value_ae 0 w,
    ThirdSobolevH1Multiplier.transposeTest_gradient_ae 0 w] with x h1 h2 h3 h4
  intro i
  have h1i := congrArg (fun v : CoefficientFiber rank => v i) h1
  have h2i := congrArg (fun v : CoefficientFiber rank => v i) h2
  have h4i := congrArg (fun v : CoefficientFiber rank => v i) h4
  change SobolevTraceLinear.graphGradient (rightTest hr T w) x i = MatrixFiber.transpose
    (ThirdSobolevH1Multiplier.leftGradient 0 hr T (ThirdSobolevH1Multiplier.transposeTest 0 w) x i) at h1i
  change ThirdSobolevH1Multiplier.leftGradient 0 hr T (ThirdSobolevH1Multiplier.transposeTest 0 w) x i =
    gradient (ball (0 : Domain) r) T x i*SobolevTraceLinear.graphValue (ThirdSobolevH1Multiplier.transposeTest 0 w) x +
      value (ball (0 : Domain) r) T x*SobolevTraceLinear.graphGradient (ThirdSobolevH1Multiplier.transposeTest 0 w) x i at h2i
  change SobolevTraceLinear.graphGradient (ThirdSobolevH1Multiplier.transposeTest 0 w) x i =
    MatrixFiber.transpose (SobolevTraceLinear.graphGradient w x i) at h4i
  rw [h1i,h2i,h3,h4i]
  simp only [MatrixFiber.transpose_add,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]
  abel

theorem divergence_ae (S : Strong rank r) :
    Geometry.WeakNormalBallTrace.weakDivergence (fun i => ThirdNeumannOperator.hessianRowTwo i S) =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => ∑ i : Fin 4, hessian (ball (0 : Domain) r) S x i i := by
  filter_upwards [NeumannBoundaryH2Trace.weakDivergence_ae (fun i => ThirdNeumannOperator.hessianRowTwo i S),
    ae_all_iff.mpr (fun i => FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
      (row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) S))),
    ae_all_iff.mpr (fun i => row_ae (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) S))] with x hd hl hrw
  exact hd.trans (Finset.sum_congr rfl fun i _ => congrArg (fun v : CoefficientFiber rank => v i) ((hl i).trans (hrw i)))

theorem left_green (T S : Strong rank r) (w : Test rank r) :
    inner ℝ (leftFlux hr T S) (SobolevTraceLinear.graphGradient w) +
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (leftSource hr T S)) (SobolevTraceLinear.graphValue w) =
        r^3*inner ℝ (ThirdNeumannOperator.normal hr S) (SobolevTraceLinear.traceL hr (leftTest hr T w)) := by
  let Q := leftTest hr T w
  have hp : (fun x => inner ℝ (ThirdNeumannOperator.gradientTwo S x) (SobolevTraceLinear.graphGradient Q x) +
      inner ℝ (Geometry.WeakNormalBallTrace.weakDivergence (fun i => ThirdNeumannOperator.hessianRowTwo i S) x)
        (SobolevTraceLinear.graphValue Q x)) =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => inner ℝ (leftFlux hr T S x) (SobolevTraceLinear.graphGradient w x) +
        inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (leftSource hr T S) x) (SobolevTraceLinear.graphValue w x) := by
    filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (gradient (ball (0 : Domain) r) S),
      leftTest_gradient_ae hr T w,leftTest_value_ae hr T w,divergence_ae S,leftFlux_ae hr T S,
      FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (leftSource hr T S),leftSource_ae hr T S]
      with x hDS hQ hQv hd hflux hl hs
    dsimp only [Q]
    change ThirdNeumannOperator.gradientTwo S x = gradient (ball (0 : Domain) r) S x at hDS
    rw [hDS,hQv,hd,hl,hs]
    simp only [PiLp.inner_apply,sum_inner,inner_add_left]
    simp_rw [hQ,inner_add_right,← MatrixFiber.inner_mul_left,hflux]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he := Geometry.WeakNormalBallTrace.green 0 hr
    (fun i => ThirdNeumannOperator.derivativeValueTwo i S) (fun i => ThirdNeumannOperator.hessianRowTwo i S)
    (ThirdNeumannOperator.weak_row_two S) (SobolevTraceLinear.graphValue Q) (SobolevTraceLinear.graphGradient Q)
    (SobolevTraceLinear.weak_gradient Q)
  rw [ThirdNeumannOperator.gradientPairing_eq,← ThirdNeumannOperator.normal_apply] at he
  have hpair : inner ℝ (ThirdNeumannOperator.gradientTwo S) (SobolevTraceLinear.graphGradient Q) +
      inner ℝ (Geometry.WeakNormalBallTrace.weakDivergence (fun i => ThirdNeumannOperator.hessianRowTwo i S)) (SobolevTraceLinear.graphValue Q) =
      inner ℝ (leftFlux hr T S) (SobolevTraceLinear.graphGradient w) +
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (leftSource hr T S)) (SobolevTraceLinear.graphValue w) := by
    exact (inner_sum_integral (domainMeasure (ball (0 : Domain) r)) _ _ _ _).trans
      ((integral_congr_ae hp).trans (inner_sum_integral (domainMeasure (ball (0 : Domain) r)) _ _ _ _).symm)
  exact hpair.symm.trans he

theorem right_green (S T : Strong rank r) (w : Test rank r) :
    inner ℝ (rightFlux hr S T) (SobolevTraceLinear.graphGradient w) +
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (rightSource hr S T)) (SobolevTraceLinear.graphValue w) =
        r^3*inner ℝ (ThirdNeumannOperator.normal hr S) (SobolevTraceLinear.traceL hr (rightTest hr T w)) := by
  let Q := rightTest hr T w
  have hp : (fun x => inner ℝ (ThirdNeumannOperator.gradientTwo S x) (SobolevTraceLinear.graphGradient Q x) +
      inner ℝ (Geometry.WeakNormalBallTrace.weakDivergence (fun i => ThirdNeumannOperator.hessianRowTwo i S) x)
        (SobolevTraceLinear.graphValue Q x)) =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => inner ℝ (rightFlux hr S T x) (SobolevTraceLinear.graphGradient w x) +
        inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (rightSource hr S T) x) (SobolevTraceLinear.graphValue w x) := by
    filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (gradient (ball (0 : Domain) r) S),
      rightTest_gradient_ae hr T w,rightTest_value_ae hr T w,divergence_ae S,rightFlux_ae hr S T,
      FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (rightSource hr S T),rightSource_ae hr S T]
      with x hDS hQ hQv hd hflux hl hs
    dsimp only [Q]
    change ThirdNeumannOperator.gradientTwo S x = gradient (ball (0 : Domain) r) S x at hDS
    rw [hDS,hQv,hd,hl,hs]
    simp only [PiLp.inner_apply,sum_inner,inner_add_left]
    simp_rw [hQ,inner_add_right,← MatrixFiber.inner_mul_right,hflux]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he := Geometry.WeakNormalBallTrace.green 0 hr
    (fun i => ThirdNeumannOperator.derivativeValueTwo i S) (fun i => ThirdNeumannOperator.hessianRowTwo i S)
    (ThirdNeumannOperator.weak_row_two S) (SobolevTraceLinear.graphValue Q) (SobolevTraceLinear.graphGradient Q)
    (SobolevTraceLinear.weak_gradient Q)
  rw [ThirdNeumannOperator.gradientPairing_eq,← ThirdNeumannOperator.normal_apply] at he
  have hpair : inner ℝ (ThirdNeumannOperator.gradientTwo S) (SobolevTraceLinear.graphGradient Q) +
      inner ℝ (Geometry.WeakNormalBallTrace.weakDivergence (fun i => ThirdNeumannOperator.hessianRowTwo i S)) (SobolevTraceLinear.graphValue Q) =
      inner ℝ (rightFlux hr S T) (SobolevTraceLinear.graphGradient w) +
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (rightSource hr S T)) (SobolevTraceLinear.graphValue w) := by
    exact (inner_sum_integral (domainMeasure (ball (0 : Domain) r)) _ _ _ _).trans
      ((integral_congr_ae hp).trans (inner_sum_integral (domainMeasure (ball (0 : Domain) r)) _ _ _ _).symm)
  exact hpair.symm.trans he

theorem left_pairing_zero (T S : Strong rank r) (hS : ThirdNeumannOperator.normal hr S = 0) (w : Test rank r) :
    inner ℝ (leftFlux hr T S) (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (leftSource hr T S)) (SobolevTraceLinear.graphValue w) := by
  have h := left_green hr T S w
  rw [hS,inner_zero_left,mul_zero] at h
  linarith

theorem right_pairing_zero (S T : Strong rank r) (hS : ThirdNeumannOperator.normal hr S = 0) (w : Test rank r) :
    inner ℝ (rightFlux hr S T) (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (rightSource hr S T)) (SobolevTraceLinear.graphValue w) := by
  have h := right_green hr S T w
  rw [hS,inner_zero_left,mul_zero] at h
  linarith

end
end YangMillsUniqueness.Spatial.NonlinearCoulombGeometric
