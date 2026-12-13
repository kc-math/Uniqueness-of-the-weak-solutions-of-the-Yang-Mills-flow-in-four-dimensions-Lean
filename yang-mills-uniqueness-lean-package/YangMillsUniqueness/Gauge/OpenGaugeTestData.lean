import YangMillsUniqueness.Gauge.OpenWeakGaugeConjugation
import YangMillsUniqueness.Gauge.MeasurableMatrixConjugation
import YangMillsUniqueness.Gauge.CompactSmoothTestLp

/-! Constructed bounded W1,2 adjoint tests through a rough gauge on any
open finite-volume Euclidean domain. Value, logarithmic derivative,
ordinary weak derivative and norm estimates are actual Lp classes. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeTestData
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment WeakNeumannSolver
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (2 : ℝ≥0∞) ∞ 2 := ⟨by simp⟩
variable {rank : ℕ} {U : Set Domain}
  (S : Lp (MatrixFiber rank) 2 (domainMeasure U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
  (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)

def logarithmicDerivative : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  GaugeGradientBound.leftLp (MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable S))
    (hS.mono fun x hx => GaugeGradientBound.transpose_orthogonal (S x) hx) D

theorem logarithmicDerivative_ae : ∀ᵐ x ∂domainMeasure U, ∀ i,
    logarithmicDerivative S D hS x i=MatrixFiber.transpose (S x)*D x i := by
  filter_upwards [GaugeGradientBound.leftLp_ae
    (MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable S))
    (hS.mono fun x hx => GaugeGradientBound.transpose_orthogonal (S x) hx) D] with x hx
  intro i
  change logarithmicDerivative S D hS x=_ at hx
  rw [hx]
  simp only [GaugeForcing.action_apply,MatrixFiber.transposeL_apply,MatrixFiber.transpose_transpose,mul_one]

theorem norm_logarithmicDerivative : ‖logarithmicDerivative S D hS‖=‖D‖ :=
  GaugeGradientBound.norm_leftLp _ _ _

variable [IsFiniteMeasure (domainMeasure U)]
  (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)

def value (p : ℝ≥0∞) : Lp (MatrixFiber rank) p (domainMeasure U) :=
  MeasurableMatrixConjugation.action S hS (CompactSmoothTestLp.value (domainMeasure U) p φ hφ.continuous hc)

theorem value_ae (p : ℝ≥0∞) : value S hS φ hφ hc p =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawValue S φ := by
  filter_upwards [MeasurableMatrixConjugation.action_ae S hS
    (CompactSmoothTestLp.value (domainMeasure U) p φ hφ.continuous hc),
    CompactSmoothTestLp.value_ae (domainMeasure U) p φ hφ.continuous hc] with x he hx
  exact he.trans (by rw [hx]; rfl)

theorem norm_value (p : ℝ≥0∞) :
    ‖value S hS φ hφ hc p‖=‖CompactSmoothTestLp.value (domainMeasure U) p φ hφ.continuous hc‖ :=
  MeasurableMatrixConjugation.norm_action S hS _

theorem same_values : value S hS φ hφ hc 2 =ᵐ[domainMeasure U] value S hS φ hφ hc ∞ :=
  (value_ae S hS φ hφ hc 2).trans (value_ae S hS φ hφ hc ∞).symm

theorem bound (p : ℝ≥0∞) {C : ℝ} (hb : ∀ x, ‖φ x‖≤C) :
    ∀ᵐ x ∂domainMeasure U, ‖value S hS φ hφ hc p x‖≤C := by
  filter_upwards [value_ae S hS φ hφ hc p,hS] with x he ho
  rw [he,OpenWeakGaugeConjugation.rawValue,MeasurableMatrixConjugation.norm_raw ho]
  exact hb x

theorem support (p : ℝ≥0∞) :
    ∀ᵐ x ∂domainMeasure U, x ∉ tsupport φ → value S hS φ hφ hc p x=0 := by
  filter_upwards [value_ae S hS φ hφ hc p] with x he
  intro hx
  rw [he,OpenWeakGaugeConjugation.rawValue,image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]

def derivativeBase : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  GaugeForcing.toLp (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS
    (CompactSmoothTestLp.gradient (domainMeasure U) φ hφ hc)

theorem derivativeBase_ae : ∀ᵐ x ∂domainMeasure U, ∀ i,
    derivativeBase S hS φ hφ hc x i=
      MatrixFiber.transpose (S x)*fderiv ℝ φ x (EuclideanSpace.single i 1)*S x := by
  filter_upwards [GaugeForcing.toLp_ae (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS
    (CompactSmoothTestLp.gradient (domainMeasure U) φ hφ hc),
    CompactSmoothTestLp.gradient_ae (domainMeasure U) φ hφ hc] with x he hx
  intro i
  change derivativeBase S hS φ hφ hc x=_ at he
  rw [he,hx,GaugeForcing.action_apply,SmoothWeakGradient.coordinateGradient_apply]

def bracket : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  coefficientBracketBilin.holderL (domainMeasure U) 2 ∞ 2
    (logarithmicDerivative S D hS) (value S hS φ hφ hc ∞)

theorem bracket_ae : bracket S D hS φ hφ hc =ᵐ[domainMeasure U] fun x =>
    coefficientBracket (logarithmicDerivative S D hS x) (value S hS φ hφ hc ∞ x) :=
  coefficientBracketBilin.coeFn_holder (r := (2 : ℝ≥0∞)) _ _

def gradient : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  derivativeBase S hS φ hφ hc-bracket S D hS φ hφ hc

theorem gradient_ae : gradient S D hS φ hφ hc =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawGradient S D φ := by
  filter_upwards [Lp.coeFn_sub (derivativeBase S hS φ hφ hc) (bracket S D hS φ hφ hc),
    derivativeBase_ae S hS φ hφ hc,bracket_ae S D hS φ hφ hc,
    logarithmicDerivative_ae S D hS,value_ae S hS φ hφ hc ∞] with x hs hd hb hl hv
  change gradient S D hS φ hφ hc x=_ at hs
  rw [hs,Pi.sub_apply,hb]
  apply PiLp.ext
  intro i
  change derivativeBase S hS φ hφ hc x i-
    ⁅logarithmicDerivative S D hS x i,value S hS φ hφ hc ∞ x⁆=_
  rw [hd i,hl i,hv]
  rfl

theorem weakGradient (hU : IsOpen U) (hw : WeakGradient U S D) :
    WeakGradient U (value S hS φ hφ hc 2) (gradient S D hS φ hφ hc) :=
  SmoothWeakGradient.weakGradient_congr (OpenWeakGaugeConjugation.weakGradient hU S D hw hS φ hφ)
    (value_ae S hS φ hφ hc 2).symm (gradient_ae S D hS φ hφ hc).symm

theorem norm_gradient_le : ‖gradient S D hS φ hφ hc‖ ≤
    ‖CompactSmoothTestLp.gradient (domainMeasure U) φ hφ hc‖+
      2*‖D‖*‖CompactSmoothTestLp.value (domainMeasure U) ∞ φ hφ.continuous hc‖ := by
  have hb : ‖bracket S D hS φ hφ hc‖ ≤ 2*‖logarithmicDerivative S D hS‖*‖value S hS φ hφ hc ∞‖ :=
    (coefficientBracketBilin.norm_holder_apply_apply_le (logarithmicDerivative S D hS)
      (value S hS φ hφ hc ∞)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right norm_coefficientBracketBilin_le (norm_nonneg _)) (norm_nonneg _))
  have hn : ‖derivativeBase S hS φ hφ hc‖=‖CompactSmoothTestLp.gradient (domainMeasure U) φ hφ hc‖ :=
    GaugeForcing.norm_toLp _ _ _ _ _
  exact (norm_sub_le _ _).trans ((add_le_add (le_of_eq hn) hb).trans_eq (by
    rw [norm_logarithmicDerivative,norm_value]))

end
end YangMillsUniqueness.Gauge.OpenGaugeTestData
