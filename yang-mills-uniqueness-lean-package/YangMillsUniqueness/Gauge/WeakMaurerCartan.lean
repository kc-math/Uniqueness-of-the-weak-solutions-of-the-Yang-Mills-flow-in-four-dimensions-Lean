import YangMillsUniqueness.Spatial.WeakExteriorProduct
import YangMillsUniqueness.Spatial.WeakOrthogonalTangent

/-!
# The actual Maurer--Cartan equation for W1,2 orthogonal gauges

Orthogonality constructs S-transpose dS in L2. The proved distributional
exterior product rule and weak tangency give its zero curvature. No
second derivative of S, H1 regularity of the resulting connection or
smooth target-valued approximating gauges are assumed.
-/

namespace YangMillsUniqueness.Gauge.WeakMaurerCartan

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakExterior WeakExteriorProduct WeakOrthogonalTangent
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

private theorem transpose_measurable (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    AEStronglyMeasurable (fun x => MatrixFiber.transpose (S x)) (domainMeasure (ball c r)) :=
  MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable S)

def logarithmicDerivative (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  GaugeGradientBound.leftLp (transpose_measurable S)
    (hS.mono fun _ hx => GaugeGradientBound.transpose_orthogonal _ hx) D

theorem logarithmicDerivative_ae (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      logarithmicDerivative S D hS x i = MatrixFiber.transpose (S x) * D x i := by
  filter_upwards [GaugeGradientBound.leftLp_ae (transpose_measurable S)
    (hS.mono fun _ hx => GaugeGradientBound.transpose_orthogonal _ hx) D] with x hx
  change logarithmicDerivative S D hS x = _ at hx
  intro i
  rw [hx]
  simp only [GaugeForcing.action_apply, MatrixFiber.transpose_transpose, mul_one]

theorem norm_logarithmicDerivative (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ‖logarithmicDerivative S D hS‖ = ‖D‖ := GaugeGradientBound.norm_leftLp _ _ _

/-- The pointwise inverse derivative formula is a consequence of weak
tangency when applied to the actual almost-everywhere derivative. -/
theorem transpose_direction_eq (S d : MatrixFiber rank)
    (hS : S * MatrixFiber.transpose S = 1)
    (hd : MatrixFiber.transpose (MatrixFiber.transpose S * d) = -(MatrixFiber.transpose S * d)) :
    MatrixFiber.transpose d = -(MatrixFiber.transpose S * d * MatrixFiber.transpose S) := by
  have h := congrArg (fun Q => Q * MatrixFiber.transpose S) hd
  simpa only [MatrixFiber.transpose_mul, MatrixFiber.transpose_transpose,
    mul_assoc, hS, mul_one, neg_mul] using h

/-- The literal distributional Maurer--Cartan identity holds for every
actual orthogonal W1,2 gauge. -/
theorem weakCurvature_logarithmicDerivative_zero (hr : 0 < r)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S D)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    WeakCurvature (ball c r) (logarithmicDerivative S D hS) (fun _ => 0) := by
  change WeakCurl (ball c r) (logarithmicDerivative S D hS)
    (fun x => 0 - HilbertCurvature.bracketFiber (logarithmicDerivative S D hS x) (logarithmicDerivative S D hS x))
  apply (weakCurl_primitive hr (transposeValue S) (transposeGradient D)
    (weakGradient_transpose S D hw) S D hw).congr
  · filter_upwards [primitive_ae (transposeValue S) D, transposeValue_ae S,
      logarithmicDerivative_ae S D hS] with x hp ht hl
    rw [hp, ht]
    ext i
    exact (hl i).symm
  · filter_upwards [wedge_ae (transposeGradient D) D, transposeGradient_ae D,
      logarithmicDerivative_ae S D hS, logarithmicDerivative_skew hr S D hw hS, hS]
      with x hwedge ht hl hsk ho
    rw [hwedge]
    ext i j
    simp only [wedgeFiber_apply, PiLp.sub_apply, PiLp.zero_apply,
      HilbertCurvature.bracketFiber, PiLp.toLp_apply, Ring.lie_def, zero_sub, PiLp.neg_apply]
    rw [ht i, ht j, hl i, hl j,
      transpose_direction_eq (S x) (D x i) ho (hsk i), transpose_direction_eq (S x) (D x j) ho (hsk j)]
    noncomm_ring

end
end YangMillsUniqueness.Gauge.WeakMaurerCartan
