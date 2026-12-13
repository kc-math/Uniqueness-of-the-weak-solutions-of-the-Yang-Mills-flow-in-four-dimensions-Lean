import YangMillsUniqueness.Spatial.NonlinearCoulombData
import YangMillsUniqueness.Spatial.ThirdSobolevH1Multiplier

/-!
# Full weak transformed-connection identity without coefficient derivatives

The full normal Coulomb condition is tested with the actual H1 potential
T-transpose*w*S-transpose. The mixed Sobolev multipliers construct this
test. Frobenius duality then identifies the L3 connection part of the
nonlinear divergence expression against every genuine H1 test.
-/

namespace YangMillsUniqueness.Spatial.NonlinearCoulombConnection
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph NonlinearCoulombData ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def coefficientExpansion (a : Coefficient rank c r) :
    NonlinearCoulombData.Space rank c r →L[ℝ] NonlinearCoulombData.Space rank c r →L[ℝ] MatrixThree rank c r :=
  expansion c hr a - expansion (rank := rank) c hr 0

theorem coefficientExpansion_ae (a : Coefficient rank c r) (T S : NonlinearCoulombData.Space rank c r) :
    coefficientExpansion c hr a T S =ᵐ[domainMeasure (ball c r)] fun x => ∑ i : Fin 4,
      (gradient (ball c r) T x i*a x i*value (ball c r) S x +
        value (ball c r) T x*(a x i*gradient (ball c r) S x i)) := by
  filter_upwards [Lp.coeFn_sub (expansion c hr a T S) (expansion (rank := rank) c hr 0 T S),
    expansion_ae c hr a T S,expansion_ae c hr 0 T S,
    Lp.coeFn_zero (E := CoefficientFiber rank) (p := (4 : ℝ≥0∞)) (μ := domainMeasure (ball c r))]
    with x hs ha hz h0
  change (expansion c hr a T S-expansion (rank := rank) c hr 0 T S) x = _
  rw [hs]
  change expansion c hr a T S x-expansion (rank := rank) c hr 0 T S x = _
  rw [ha,hz,h0]
  simp only [Pi.zero_apply,PiLp.zero_apply,mul_zero,zero_mul,zero_add]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  abel

def fluxComponent (a : Coefficient rank c r) (T S : NonlinearCoulombData.Space rank c r) (i : Fin 4) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  FiniteMeasureLp.fourToTwo (domainMeasure (ball c r))
    (mulLp (domainMeasure (ball c r)) 4 ∞ 4
      (mulLp (domainMeasure (ball c r)) ∞ 4 4 (ThirdSobolevBounded.valueInfinityL c hr T) (coefficientComponent c i a))
      (ThirdSobolevBounded.valueInfinityL c hr S))

theorem fluxComponent_ae (a : Coefficient rank c r) (T S : NonlinearCoulombData.Space rank c r) (i : Fin 4) :
    fluxComponent c hr a T S i =ᵐ[domainMeasure (ball c r)] fun x => value (ball c r) T x*a x i*value (ball c r) S x := by
  filter_upwards [FiniteMeasureLp.fourToTwo_ae (domainMeasure (ball c r))
      (mulLp (domainMeasure (ball c r)) 4 ∞ 4
        (mulLp (domainMeasure (ball c r)) ∞ 4 4 (ThirdSobolevBounded.valueInfinityL c hr T) (coefficientComponent c i a))
        (ThirdSobolevBounded.valueInfinityL c hr S)),
    mulLp_ae (domainMeasure (ball c r)) 4 ∞ 4
      (mulLp (domainMeasure (ball c r)) ∞ 4 4 (ThirdSobolevBounded.valueInfinityL c hr T) (coefficientComponent c i a))
      (ThirdSobolevBounded.valueInfinityL c hr S),
    mulLp_ae (domainMeasure (ball c r)) ∞ 4 4 (ThirdSobolevBounded.valueInfinityL c hr T) (coefficientComponent c i a),
    ThirdSobolevBounded.valueInfinityL_ae c hr T,ThirdSobolevBounded.valueInfinityL_ae c hr S,
    coefficientComponent_ae c a i] with x hl hp hm hT hS ha
  exact hl.trans (hp.trans (congrArg₂ (· * ·) (hm.trans (congrArg₂ (· * ·) hT ha)) hS))

def flux (a : Coefficient rank c r) (T S : NonlinearCoulombData.Space rank c r) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 (fluxComponent c hr a T S)

theorem flux_ae (a : Coefficient rank c r) (T S : NonlinearCoulombData.Space rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      flux c hr a T S x i = value (ball c r) T x*a x i*value (ball c r) S x := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 (fluxComponent c hr a T S),
    ae_all_iff.mpr (fluxComponent_ae c hr a T S)] with x hs hi
  intro i
  exact congrArg (fun v : CoefficientFiber rank => v i) hs |>.trans (hi i)

def pullTest (T S : NonlinearCoulombData.Space rank c r) (w : SobolevTraceLinear.Space rank c r) :
    SobolevTraceLinear.Space rank c r :=
  ThirdSobolevH1Multiplier.transposeTest c
    (ThirdSobolevH1Multiplier.rightProduct c hr
      (ThirdSobolevH1Multiplier.leftProduct c hr S (ThirdSobolevH1Multiplier.transposeTest c w)) T)

theorem pullTest_gradient_ae (T S : NonlinearCoulombData.Space rank c r)
    (w : SobolevTraceLinear.Space rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      SobolevTraceLinear.graphGradient (pullTest c hr T S w) x i =
        MatrixFiber.transpose (gradient (ball c r) T x i)*SobolevTraceLinear.graphValue w x*MatrixFiber.transpose (value (ball c r) S x) +
        MatrixFiber.transpose (value (ball c r) T x)*SobolevTraceLinear.graphGradient w x i*MatrixFiber.transpose (value (ball c r) S x) +
        MatrixFiber.transpose (value (ball c r) T x)*SobolevTraceLinear.graphValue w x*MatrixFiber.transpose (gradient (ball c r) S x i) := by
  let W := ThirdSobolevH1Multiplier.transposeTest c w
  let P := ThirdSobolevH1Multiplier.leftProduct c hr S W
  let R := ThirdSobolevH1Multiplier.rightProduct c hr P T
  filter_upwards [ThirdSobolevH1Multiplier.transposeTest_gradient_ae c R,
    ThirdSobolevH1Multiplier.rightGradient_ae c hr P T,
    ThirdSobolevH1Multiplier.leftGradient_ae c hr S W,
    ThirdSobolevH1Multiplier.leftValue_ae c hr S W,
    ThirdSobolevH1Multiplier.transposeTest_value_ae c w,
    ThirdSobolevH1Multiplier.transposeTest_gradient_ae c w] with x hQ hR hP hPv hW hDW
  intro i
  have hqi := congrArg (fun v : CoefficientFiber rank => v i) hQ
  change SobolevTraceLinear.graphGradient (pullTest c hr T S w) x i =
    MatrixFiber.transpose (SobolevTraceLinear.graphGradient R x i) at hqi
  rw [hqi]
  have hri := congrArg (fun v : CoefficientFiber rank => v i) hR
  change SobolevTraceLinear.graphGradient R x i =
    SobolevTraceLinear.graphGradient P x i*value (ball c r) T x +
      SobolevTraceLinear.graphValue P x*gradient (ball c r) T x i at hri
  have hpi := congrArg (fun v : CoefficientFiber rank => v i) hP
  change SobolevTraceLinear.graphGradient P x i =
    gradient (ball c r) S x i*SobolevTraceLinear.graphValue W x +
      value (ball c r) S x*SobolevTraceLinear.graphGradient W x i at hpi
  have hdwi := congrArg (fun v : CoefficientFiber rank => v i) hDW
  change SobolevTraceLinear.graphGradient W x i = MatrixFiber.transpose (SobolevTraceLinear.graphGradient w x i) at hdwi
  change SobolevTraceLinear.graphValue P x = value (ball c r) S x*SobolevTraceLinear.graphValue W x at hPv
  change SobolevTraceLinear.graphValue W x = MatrixFiber.transpose (SobolevTraceLinear.graphValue w x) at hW
  rw [hri,hpi,hPv,hW,hdwi]
  simp only [MatrixFiber.transpose_add,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]
  noncomm_ring

theorem inner_transposed_product (a T S w : MatrixFiber rank) :
    inner ℝ a (MatrixFiber.transpose T*w*MatrixFiber.transpose S) = inner ℝ (T*a*S) w := by
  rw [MatrixFiber.inner_mul_right,MatrixFiber.inner_mul_left,mul_assoc]

theorem pairing (a : Coefficient rank c r) (ha : WeakNormalCoulomb (ball c r) a)
    (T S : NonlinearCoulombData.Space rank c r) (w : SobolevTraceLinear.Space rank c r) :
    inner ℝ (flux c hr a T S) (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r)) (coefficientExpansion c hr a T S))
        (SobolevTraceLinear.graphValue w) := by
  let Q := pullTest c hr T S w
  have ha2 : MemLp a 2 (domainMeasure (ball c r)) := (Lp.memLp a).mono_exponent (by norm_num)
  have hi : Integrable (fun x => inner ℝ (a x) (SobolevTraceLinear.graphGradient Q x)) (domainMeasure (ball c r)) :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 ha2 (Lp.memLp _))
  have hz := ha (SobolevTraceLinear.graphValue Q) (SobolevTraceLinear.graphGradient Q)
    ⟨Lp.memLp _,Lp.memLp _,SobolevTraceLinear.weak_gradient Q⟩ hi
  have hpoint : (fun x => inner ℝ (a x) (SobolevTraceLinear.graphGradient Q x)) =ᵐ[domainMeasure (ball c r)]
      fun x => inner ℝ (flux c hr a T S x) (SobolevTraceLinear.graphGradient w x) +
        inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r)) (coefficientExpansion c hr a T S) x)
          (SobolevTraceLinear.graphValue w x) := by
    filter_upwards [pullTest_gradient_ae c hr T S w,flux_ae c hr a T S,
      FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (coefficientExpansion c hr a T S),
      coefficientExpansion_ae c hr a T S] with x hQ hflux hl hc
    dsimp only [Q]
    simp only [PiLp.inner_apply]
    simp_rw [hQ,inner_add_right,inner_transposed_product,hflux]
    rw [hl,hc,sum_inner]
    simp only [inner_add_left]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc (value (ball c r) T x) (a x i) (gradient (ball c r) S x i)]
    ring
  have he : inner ℝ (flux c hr a T S) (SobolevTraceLinear.graphGradient w) +
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball c r)) (coefficientExpansion c hr a T S))
        (SobolevTraceLinear.graphValue w) = 0 := by
    rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),
      ← integral_congr_ae hpoint]
    exact hz
  linarith

end
end YangMillsUniqueness.Spatial.NonlinearCoulombConnection
