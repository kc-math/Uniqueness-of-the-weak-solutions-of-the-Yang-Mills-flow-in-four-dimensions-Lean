import YangMillsUniqueness.Gauge.TensorCurvatureTransfer
import YangMillsUniqueness.Spatial.WeakOrthogonalTangent

/-!
# Actual smooth physical data under a weak orthogonal gauge

The physical connection and curvature have constructed Euclidean L2
classes. Orthogonal conjugation preserves their norms. The conjugated
connection has an actual L1 weak gradient, built from the proved smooth
multiplier and W1,2 product rules. No full derivative of the transformed
connection, or second derivative of the gauge, is assumed.
-/

namespace YangMillsUniqueness.Gauge.SmoothConnectionGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakOrthogonalTangent BallPoincare
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

def valueField (A : MatrixConnection rank) (x : Domain) : CoefficientFiber rank := WithLp.toLp 2 (A x)

theorem continuous_valueField (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) : Continuous (valueField A) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => (hA i).continuous))

def valueLp (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r (continuous_valueField A hA)).mono_exponent le_top).toLp
    (valueField A)

theorem valueLp_ae (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    valueLp c r A hA =ᵐ[domainMeasure (ball c r)] valueField A := MemLp.coeFn_toLp _

def curvatureField (A : MatrixConnection rank) (x : Domain) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => CoordinateCurvature.curvature A x i j))

theorem continuous_curvatureField (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) : Continuous (curvatureField A) := by
  have hc := CoordinateCurvature.continuous_curvature A (fun i => (hA i).of_le (by simp))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi (fun j => (continuous_apply j).comp ((continuous_apply i).comp hc)))

def curvatureLp (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)) :=
  ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r (continuous_curvatureField A hA)).mono_exponent le_top).toLp
    (curvatureField A)

theorem curvatureLp_ae (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    curvatureLp c r A hA =ᵐ[domainMeasure (ball c r)] curvatureField A := MemLp.coeFn_toLp _

theorem norm_curvatureLp_sq (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) :
    ‖curvatureLp c r A hA‖ ^ 2 =
      2 * ∫ x, CoordinateCurvature.twoFormNormSq (CoordinateCurvature.curvature A x) ∂domainMeasure (ball c r) :=
  HilbertCurvature.norm_tensor_sq_eq_twice_form_energy _ _ _ (curvatureLp_ae c r A hA)

variable {c : Domain} {r : ℝ}

def conjugated (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  GaugeForcing.toLp (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS (valueLp c r A hA)

theorem conjugated_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ j, conjugated A hA S hS x j =
      MatrixFiber.transpose (S x) * A x j * S x := by
  filter_upwards [GaugeForcing.toLp_ae (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS
    (valueLp c r A hA), valueLp_ae c r A hA] with x hx ha
  change conjugated A hA S hS x = _ at hx
  intro j
  rw [hx, ha]
  rfl

theorem norm_conjugated (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ‖conjugated A hA S hS‖ = ‖valueLp c r A hA‖ := GaugeForcing.norm_toLp _ _ _ _ _

def leftFactor (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) (j : Fin 4) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  SmoothMatrixMultiplier.rightValue c r (fun x => A x j) (hA j).continuous (transposeValue S)

def leftGradient (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (j : Fin 4) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  SmoothMatrixMultiplier.productGradient c r (fun x => A x j) ((hA j).of_le (by simp))
    (transposeValue S) (transposeGradient D)

theorem leftFactor_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) (j : Fin 4) :
    leftFactor A hA S j =ᵐ[domainMeasure (ball c r)] fun x => MatrixFiber.transpose (S x) * A x j := by
  filter_upwards [SmoothMatrixMultiplier.rightValue_ae c r (fun x => A x j) (hA j).continuous (transposeValue S),
    transposeValue_ae S] with x hx ht
  change leftFactor A hA S j x = _ at hx
  rw [hx, ht]

theorem leftGradient_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (j : Fin 4) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, leftGradient A hA S D j x i =
      MatrixFiber.transpose (D x i) * A x j + MatrixFiber.transpose (S x) * CoordinateCurvature.derivativeArray A x i j := by
  filter_upwards [SmoothMatrixMultiplier.productGradient_ae c r (fun x => A x j) ((hA j).of_le (by simp))
    (transposeValue S) (transposeGradient D), transposeValue_ae S, transposeGradient_ae D] with x hx ht hD
  intro i
  change ∀ i, leftGradient A hA S D j x i = _ at hx
  rw [hx i, ht, hD i]
  rfl

def conjugatedGradient (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (j : Fin 4) :
    Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r)) :=
  WeakMatrixProduct.gradientProduct (leftFactor A hA S j) (leftGradient A hA S D j) S D

theorem conjugatedGradient_ae (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (j : Fin 4) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, conjugatedGradient A hA S D j x i =
      (MatrixFiber.transpose (D x i) * A x j + MatrixFiber.transpose (S x) * CoordinateCurvature.derivativeArray A x i j) * S x +
        (MatrixFiber.transpose (S x) * A x j) * D x i := by
  filter_upwards [WeakMatrixProduct.gradientProduct_ae (leftFactor A hA S j) (leftGradient A hA S D j) S D,
    leftFactor_ae A hA S j, leftGradient_ae A hA S D j] with x hx hv hG
  change ∀ i, conjugatedGradient A hA S D j x i = _ at hx
  intro i
  rw [hx i, hv, hG i]

theorem weakGradient_conjugated (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S D)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) (j : Fin 4) :
    WeakGradient (ball c r) (fun x => conjugated A hA S hS x j) (conjugatedGradient A hA S D j) := by
  have hleft : WeakGradient (ball c r) (leftFactor A hA S j) (leftGradient A hA S D j) :=
    SmoothMatrixMultiplier.weakGradient_product c hr _ (hA j) _ _ (weakGradient_transpose S D hw)
  apply SmoothWeakGradient.weakGradient_congr
    (WeakMatrixProduct.weakGradient_product hr _ _ hleft _ _ hw) ?_ (EventuallyEq.refl _ _)
  filter_upwards [WeakMatrixProduct.valueProduct_ae (leftFactor A hA S j) S,
    leftFactor_ae A hA S j, conjugated_ae A hA S hS] with x hx hv hb
  rw [hx, hv, hb j]

end
end YangMillsUniqueness.Gauge.SmoothConnectionGauge
