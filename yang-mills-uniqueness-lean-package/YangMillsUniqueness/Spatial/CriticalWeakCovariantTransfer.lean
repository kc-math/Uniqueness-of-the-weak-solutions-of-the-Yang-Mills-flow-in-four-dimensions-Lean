import YangMillsUniqueness.Spatial.BoundedGaugeConjugationTests
import YangMillsUniqueness.Spatial.BoundedCriticalFieldAlgebra
import YangMillsUniqueness.Gauge.WeakCovariantGauge
import YangMillsUniqueness.Gauge.FixedOrthogonalConjugation
import YangMillsUniqueness.Spatial.SmoothChartTwoFormCompatibility

/-! Actual H1 coefficients conjugate through bounded W1,4 weak gauges.
The SAME L2 product derivative satisfies covariant cancellation under the
literal affine gauge equation. No smooth gauge or physical H1 field is
used; the source coefficient's full H1 graph supplies its critical value. -/

namespace YangMillsUniqueness.Spatial.CriticalWeakCovariantTransfer
noncomputable section
open MeasureTheory Geometry Set Metric Filter Gauge
open WeakCoulombAlignment BoundedCriticalH1Multiplier
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0<r)
local notation "μ" => domainMeasure (ball c r)
abbrev Graph (rank : ℕ) (c : Domain) (r : ℝ) := SobolevTraceLinear.Space rank c r

def conjugate (S : Field rank c r) (F : Graph rank c r) : Graph rank c r :=
  BoundedGaugeConjugationTests.pullTest c hr S (BoundedCriticalGaugeField.transpose S) F

theorem value_ae (S : Field rank c r) (F : Graph rank c r) :
    SobolevTraceLinear.graphValue (conjugate c hr S F) =ᵐ[μ] fun x =>
      MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphValue F x*S.value x := by
  filter_upwards [BoundedGaugeConjugationTests.pullTest_value_ae c hr S
    (BoundedCriticalGaugeField.transpose S) F,BoundedCriticalGaugeField.transpose_value_ae S] with x hv ht
  change SobolevTraceLinear.graphValue (conjugate c hr S F) x=_ at hv
  rw [hv,ht,MatrixFiber.transpose_transpose]

theorem gradient_ae (S : Field rank c r) (F : Graph rank c r) :
    ∀ᵐ x ∂μ,∀ j : Fin 4,
      SobolevTraceLinear.graphGradient (conjugate c hr S F) x j=
        MatrixFiber.transpose (S.gradient x j)*SobolevTraceLinear.graphValue F x*S.value x+
        MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphGradient F x j*S.value x+
        MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphValue F x*S.gradient x j := by
  filter_upwards [BoundedGaugeConjugationTests.pullTest_gradient_ae c hr S
      (BoundedCriticalGaugeField.transpose S) F,
    BoundedCriticalGaugeField.transpose_value_ae S,
    BoundedCriticalGaugeField.transpose_gradient_ae S] with x hd hv hg
  intro j
  have hgj := congrArg (fun D : CoefficientFiber rank => D j) hg
  change (BoundedCriticalGaugeField.transpose S).gradient x j=MatrixFiber.transpose (S.gradient x j) at hgj
  have hdj := hd j
  change SobolevTraceLinear.graphGradient (conjugate c hr S F) x j=_ at hdj
  simpa only [hv,hgj,MatrixFiber.transpose_transpose] using hdj

theorem weak_gradient (S : Field rank c r) (F : Graph rank c r) :
    WeakGradient (ball c r) (SobolevTraceLinear.graphValue (conjugate c hr S F))
      (SobolevTraceLinear.graphGradient (conjugate c hr S F)) :=
  SobolevTraceLinear.weak_gradient _

theorem orthogonalTwo (S : Field rank c r)
    (hS : ∀ᵐ x ∂μ,S.value x*MatrixFiber.transpose (S.value x)=1) :
    ∀ᵐ x ∂μ,BoundedCriticalFieldAlgebra.valueTwo c S x*
      MatrixFiber.transpose (BoundedCriticalFieldAlgebra.valueTwo c S x)=1 := by
  filter_upwards [BoundedCriticalFieldAlgebra.valueTwo_ae c S,hS] with x hv hs
  rwa [hv]

include hr in
theorem transpose_derivative (S : Field rank c r)
    (hS : ∀ᵐ x ∂μ,S.value x*MatrixFiber.transpose (S.value x)=1) :
    ∀ᵐ x ∂μ,∀ j : Fin 4,MatrixFiber.transpose (S.gradient x j)=
      -(MatrixFiber.transpose (S.value x)*S.gradient x j*MatrixFiber.transpose (S.value x)) := by
  have ht := WeakOrthogonalTangent.logarithmicDerivative_skew hr
    (BoundedCriticalFieldAlgebra.valueTwo c S) (BoundedCriticalFieldAlgebra.gradientTwo c S)
    (BoundedCriticalFieldAlgebra.weak_gradient_two c S) (orthogonalTwo c S hS)
  filter_upwards [ht,BoundedCriticalFieldAlgebra.valueTwo_ae c S,
    BoundedCriticalFieldAlgebra.gradientTwo_ae c S,hS] with x ht hv hd hs
  intro j
  have hj := ht j
  rw [hv,hd] at hj
  exact WeakMaurerCartan.transpose_direction_eq (S.value x) (S.gradient x j) hs hj

def covariant (A : Lp (CoefficientFiber rank) 4 μ) (F : Graph rank c r) :
    Lp (CoefficientFiber rank) 2 μ :=
  SobolevTraceLinear.graphGradient F+
    WeakNeumannSolver.bracketL μ A (ThirdSobolevH1Multiplier.testFour c hr F)

theorem covariant_ae (A : Lp (CoefficientFiber rank) 4 μ) (F : Graph rank c r) :
    ∀ᵐ x ∂μ,∀ j : Fin 4,covariant c hr A F x j=
      SobolevTraceLinear.graphGradient F x j+⁅A x j,SobolevTraceLinear.graphValue F x⁆ := by
  filter_upwards [Lp.coeFn_add (SobolevTraceLinear.graphGradient F)
      (WeakNeumannSolver.bracketL μ A (ThirdSobolevH1Multiplier.testFour c hr F)),
    WeakNeumannSolver.bracketL_ae μ A (ThirdSobolevH1Multiplier.testFour c hr F),
    ThirdSobolevH1Multiplier.testFour_ae c hr F] with x ha hb hF
  intro j
  change covariant c hr A F x=_ at ha
  rw [ha]
  change SobolevTraceLinear.graphGradient F x j+
    WeakNeumannSolver.bracketL μ A (ThirdSobolevH1Multiplier.testFour c hr F) x j=_
  rw [hb,hF]
  rfl

theorem covariant_eq (S : Field rank c r)
    (hS : ∀ᵐ x ∂μ,S.value x*MatrixFiber.transpose (S.value x)=1)
    (A a : Lp (CoefficientFiber rank) 4 μ)
    (hAffine : ∀ᵐ x ∂μ,∀ j : Fin 4,S.gradient x j=S.value x*a x j-A x j*S.value x)
    (F : Graph rank c r) :
    covariant c hr a (conjugate c hr S F)=
      FixedOrthogonalConjugation.coefficient (BoundedCriticalFieldAlgebra.valueTwo c S)
        (orthogonalTwo c S hS) (covariant c hr A F) := by
  apply Lp.ext
  filter_upwards [covariant_ae c hr a (conjugate c hr S F),covariant_ae c hr A F,
    value_ae c hr S F,gradient_ae c hr S F,transpose_derivative c hr S hS,hAffine,hS,
    FixedOrthogonalConjugation.coefficient_ae (BoundedCriticalFieldAlgebra.valueTwo c S)
      (orthogonalTwo c S hS) (covariant c hr A F),
    BoundedCriticalFieldAlgebra.valueTwo_ae c S] with x hc hC hv hd ht he ho hQ hS2
  apply PiLp.ext
  intro j
  have hleft : MatrixFiber.transpose (S.value x)*S.value x=1 :=
    GaugeGradientBound.transpose_orthogonal (S.value x) ho
  have ha : MatrixFiber.transpose (S.value x)*A x j*S.value x+
      MatrixFiber.transpose (S.value x)*S.gradient x j=a x j := by
    rw [he j]
    calc
      _ = (MatrixFiber.transpose (S.value x)*S.value x)*a x j := by noncomm_ring
      _ = _ := by rw [hleft,one_mul]
  have halgebra :
      (MatrixFiber.transpose (S.gradient x j)*SobolevTraceLinear.graphValue F x*S.value x+
        MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphGradient F x j*S.value x+
        MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphValue F x*S.gradient x j)+
        ⁅a x j,MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphValue F x*S.value x⁆=
      MatrixFiber.transpose (S.value x)*
        (SobolevTraceLinear.graphGradient F x j+⁅A x j,SobolevTraceLinear.graphValue F x⁆)*S.value x := by
    rw [ht j]
    simpa only [ha] using CoordinateGauge.Algebra.covariant_derivative (S.value x)
      (MatrixFiber.transpose (S.value x)) (A x j) (S.gradient x j)
      (SobolevTraceLinear.graphValue F x) (SobolevTraceLinear.graphGradient F x j) ho
  have hright : FixedOrthogonalConjugation.coefficient (BoundedCriticalFieldAlgebra.valueTwo c S)
      (orthogonalTwo c S hS) (covariant c hr A F) x j=
      MatrixFiber.transpose (S.value x)*
        (SobolevTraceLinear.graphGradient F x j+⁅A x j,SobolevTraceLinear.graphValue F x⁆)*S.value x := by
    calc
      _ = GaugeForcing.action (BoundedCriticalFieldAlgebra.valueTwo c S x)
          (BoundedCriticalFieldAlgebra.valueTwo c S x) (covariant c hr A F x) j :=
        congrArg (fun Q : CoefficientFiber rank => Q j) hQ
      _ = MatrixFiber.transpose (BoundedCriticalFieldAlgebra.valueTwo c S x)*
          covariant c hr A F x j*BoundedCriticalFieldAlgebra.valueTwo c S x := rfl
      _ = _ := congrArg₂ (fun M N : MatrixFiber rank => MatrixFiber.transpose M*N*M) hS2 (hC j)
  calc
    _ = SobolevTraceLinear.graphGradient (conjugate c hr S F) x j+
        ⁅a x j,SobolevTraceLinear.graphValue (conjugate c hr S F) x⁆ := hc j
    _ = (MatrixFiber.transpose (S.gradient x j)*SobolevTraceLinear.graphValue F x*S.value x+
        MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphGradient F x j*S.value x+
        MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphValue F x*S.gradient x j)+
        ⁅a x j,MatrixFiber.transpose (S.value x)*SobolevTraceLinear.graphValue F x*S.value x⁆ :=
      congrArg₂ (· + ·) (hd j) (congrArg (fun Q : MatrixFiber rank => ⁅a x j,Q⁆) hv)
    _ = _ := halgebra.trans hright.symm

theorem norm_covariant (S : Field rank c r)
    (hS : ∀ᵐ x ∂μ,S.value x*MatrixFiber.transpose (S.value x)=1)
    (A a : Lp (CoefficientFiber rank) 4 μ)
    (hAffine : ∀ᵐ x ∂μ,∀ j : Fin 4,S.gradient x j=S.value x*a x j-A x j*S.value x)
    (F : Graph rank c r) : ‖covariant c hr a (conjugate c hr S F)‖=‖covariant c hr A F‖ := by
  rw [covariant_eq c hr S hS A a hAffine F,FixedOrthogonalConjugation.norm_coefficient]

theorem chart_weakGradient (w : C2ChartCoefficients.Window2)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hw : w.toWindow.image⊆ball c r)
    (S : Field rank c r) (F : Fin 4 → Fin 4 → Graph rank c r) (i k : Fin 4) :
    WeakGradient w.U
      (SmoothChartTwoFormH1.values w hSmooth hw 2 (by norm_num)
        (fun a b => SobolevTraceLinear.graphValue (conjugate c hr S (F a b))) i k)
      (SmoothChartTwoFormH1.derivatives w hSmooth hw
        (fun a b => SobolevTraceLinear.graphValue (conjugate c hr S (F a b)))
        (fun a b => SobolevTraceLinear.graphGradient (conjugate c hr S (F a b))) i k) :=
  SmoothChartTwoFormH1.weakGradient w hSmooth hw hr _ _ (fun a b => weak_gradient c hr S (F a b)) i k

end
end YangMillsUniqueness.Spatial.CriticalWeakCovariantTransfer
