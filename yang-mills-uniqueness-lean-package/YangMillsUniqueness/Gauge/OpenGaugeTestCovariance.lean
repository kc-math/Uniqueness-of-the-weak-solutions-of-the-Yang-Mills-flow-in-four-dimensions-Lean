import YangMillsUniqueness.Gauge.OpenGaugeTestData

/-! Exact covariant differentiation of the constructed bounded adjoint
test at an arbitrary L2 connection on an open domain. Weak test regularity
is proved separately; the physical connection is never differentiated. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeTestCovariance
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment WeakNeumannSolver
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (2 : ℝ≥0∞) ∞ 2 := ⟨by simp⟩
variable {rank : ℕ} {U : Set Domain}

theorem bracket_conjugate {s : MatrixFiber rank} (hs : s*MatrixFiber.transpose s=1) (a v : MatrixFiber rank) :
    ⁅MatrixFiber.transpose s*a*s,MatrixFiber.transpose s*v*s⁆ =
      MatrixFiber.transpose s*⁅a,v⁆*s := by
  have hc (z : MatrixFiber rank) : s*(MatrixFiber.transpose s*z)=z := by rw [← mul_assoc,hs,one_mul]
  simp only [Ring.lie_def,mul_sub,sub_mul,mul_assoc,hc]

variable (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
  (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)

def transformedConnection (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  OpenGaugeTestData.logarithmicDerivative S D hS+
    GaugeForcing.toLp (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS A

theorem transformedConnection_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, transformedConnection S D hS A x i =
      MatrixFiber.transpose (S x)*D x i+MatrixFiber.transpose (S x)*A x i*S x := by
  filter_upwards [Lp.coeFn_add (OpenGaugeTestData.logarithmicDerivative S D hS)
      (GaugeForcing.toLp (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS A),
    OpenGaugeTestData.logarithmicDerivative_ae S D hS,
    GaugeForcing.toLp_ae (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS A] with x ha hl hc
  intro i
  change transformedConnection S D hS A x=_ at ha
  rw [ha]
  change OpenGaugeTestData.logarithmicDerivative S D hS x i+
    GaugeForcing.toLp (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS A x i=_
  rw [hl i,hc]
  rfl

variable [IsFiniteMeasure (domainMeasure U)]
  (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)

def sourceCovariant (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  CompactSmoothTestLp.gradient (domainMeasure U) φ hφ hc+
    coefficientBracketBilin.holderL (domainMeasure U) 2 ∞ 2 A
      (CompactSmoothTestLp.value (domainMeasure U) ∞ φ hφ.continuous hc)

theorem sourceCovariant_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, sourceCovariant φ hφ hc A x i=
      fderiv ℝ φ x (EuclideanSpace.single i 1)+⁅A x i,φ x⁆ := by
  filter_upwards [Lp.coeFn_add (CompactSmoothTestLp.gradient (domainMeasure U) φ hφ hc)
      (coefficientBracketBilin.holderL (domainMeasure U) 2 ∞ 2 A
        (CompactSmoothTestLp.value (domainMeasure U) ∞ φ hφ.continuous hc)),
    CompactSmoothTestLp.gradient_ae (domainMeasure U) φ hφ hc,
    coefficientBracketBilin.coeFn_holder (r := (2 : ℝ≥0∞)) A
      (CompactSmoothTestLp.value (domainMeasure U) ∞ φ hφ.continuous hc),
    CompactSmoothTestLp.value_ae (domainMeasure U) ∞ φ hφ.continuous hc] with x ha hd hb hv
  change (coefficientBracketBilin.holderL (domainMeasure U) 2 ∞ 2 A
    (CompactSmoothTestLp.value (domainMeasure U) ∞ φ hφ.continuous hc)) x=
      coefficientBracket (A x) (CompactSmoothTestLp.value (domainMeasure U) ∞ φ hφ.continuous hc x) at hb
  intro i
  change sourceCovariant φ hφ hc A x=_ at ha
  rw [ha]
  change CompactSmoothTestLp.gradient (domainMeasure U) φ hφ hc x i+_=_
  rw [hd,hb,hv]
  rw [SmoothWeakGradient.coordinateGradient_apply]
  change (fderiv ℝ φ x) (EuclideanSpace.single i 1) + coefficientBracket (A x) (φ x) i = _
  rw [WeakNeumannSolver.coefficientBracket_apply]

def covariant (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  GaugeForcing.toLp (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS (sourceCovariant φ hφ hc A)

theorem covariant_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, covariant S hS φ hφ hc A x i=
      MatrixFiber.transpose (S x)*(fderiv ℝ φ x (EuclideanSpace.single i 1)+⁅A x i,φ x⁆)*S x := by
  filter_upwards [GaugeForcing.toLp_ae (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS
    (sourceCovariant φ hφ hc A),sourceCovariant_ae φ hφ hc A] with x he hx
  intro i
  change covariant S hS φ hφ hc A x=_ at he
  rw [he,GaugeForcing.action_apply,hx i]

def targetBracket (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  coefficientBracketBilin.holderL (domainMeasure U) 2 ∞ 2 (transformedConnection S D hS A)
    (OpenGaugeTestData.value S hS φ hφ hc ∞)

theorem targetBracket_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    targetBracket S D hS φ hφ hc A =ᵐ[domainMeasure U] fun x =>
      coefficientBracket (transformedConnection S D hS A x) (OpenGaugeTestData.value S hS φ hφ hc ∞ x) :=
  coefficientBracketBilin.coeFn_holder (r := (2 : ℝ≥0∞)) _ _

theorem covariance (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    OpenGaugeTestData.gradient S D hS φ hφ hc+targetBracket S D hS φ hφ hc A=covariant S hS φ hφ hc A := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (OpenGaugeTestData.gradient S D hS φ hφ hc) (targetBracket S D hS φ hφ hc A),
    OpenGaugeTestData.gradient_ae S D hS φ hφ hc,targetBracket_ae S D hS φ hφ hc A,
    transformedConnection_ae S D hS A,OpenGaugeTestData.value_ae S hS φ hφ hc ∞,
    covariant_ae S hS φ hφ hc A,hS] with x hs hg hb ha hv hcov ho
  rw [hs]
  apply PiLp.ext
  intro i
  change OpenGaugeTestData.gradient S D hS φ hφ hc x i+targetBracket S D hS φ hφ hc A x i=_
  rw [hg,hb,WeakNeumannSolver.coefficientBracket_apply,ha i,hv,hcov i]
  dsimp only [OpenWeakGaugeConjugation.rawGradient,OpenWeakGaugeConjugation.rawValue,PiLp.toLp_apply]
  have hadd (a b v : MatrixFiber rank) : ⁅a+b,v⁆ = ⁅a,v⁆+⁅b,v⁆ := by
    simp only [Ring.lie_def,add_mul,mul_add]
    noncomm_ring
  rw [hadd,bracket_conjugate ho,mul_add,add_mul]
  abel

theorem norm_covariant (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ‖covariant S hS φ hφ hc A‖=‖sourceCovariant φ hφ hc A‖ := GaugeForcing.norm_toLp _ _ _ _ _

theorem hasCovariantGradient (hU : IsOpen U) (hw : WeakGradient U S D)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    WeakCovariantGauge.HasCovariantGradient U (transformedConnection S D hS A)
      (OpenGaugeTestData.value S hS φ hφ hc 2) (covariant S hS φ hφ hc A) := by
  have he : OpenGaugeTestData.gradient S D hS φ hφ hc=
      covariant S hS φ hφ hc A-targetBracket S D hS φ hφ hc A :=
    eq_sub_iff_add_eq.mpr (covariance S D hS φ hφ hc A)
  apply SmoothWeakGradient.weakGradient_congr (OpenGaugeTestData.weakGradient S D hS φ hφ hc hU hw)
    Filter.EventuallyEq.rfl
  filter_upwards [Lp.coeFn_sub (covariant S hS φ hφ hc A) (targetBracket S D hS φ hφ hc A),
    targetBracket_ae S D hS φ hφ hc A,OpenGaugeTestData.same_values S hS φ hφ hc] with x hs hb hv
  rw [he,hs]
  change covariant S hS φ hφ hc A x-targetBracket S D hS φ hφ hc A x=_
  rw [hb,hv]

end
end YangMillsUniqueness.Gauge.OpenGaugeTestCovariance
