import YangMillsUniqueness.Gauge.WeakCovariantGauge
import YangMillsUniqueness.Gauge.SmoothOrbitCurvature

/-!
# Actual weak covariant curvature derivatives on a smooth gauge orbit

Compose two W1,2 orthogonal gauges, first from a smooth representative to
the rough physical connection and then to the chosen local connection.
The actual transformed curvature has L2 covariant derivatives with the
smooth representative's norms, and ordinary H1 component regularity.
No H1 premise on the intervening physical L2 connection is used.
This is the Euclidean spatial source-class bridge, not a time-integrated
or curved-bundle realization of Struwe's theorem.
-/

namespace YangMillsUniqueness.Gauge.SmoothOrbitCovariant

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakCovariantGauge WeakNeumannSolver
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}
local notation "μₓ" => domainMeasure (ball c r)

variable (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (R S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hR : ∀ᵐ x ∂domainMeasure (ball c r), R x * MatrixFiber.transpose (R x) = 1)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1)

def derivative (i j : Fin 4) : Lp (CoefficientFiber rank) 2 μₓ :=
  covariant B hB (fun x => CoordinateCurvature.curvature B x i j)
    (CoordinateCovariant.contDiff_curvature B hB i j) (WeakOrthogonalProduct.value R S hS)
    (WeakOrthogonalProduct.orthogonal R S hR hS)

theorem norm_derivative (i j : Fin 4) :
    ‖derivative B hB R S hR hS i j‖ =
      ‖SmoothConnectionGauge.valueLp c r
        (covariantCoefficients B (fun x => CoordinateCurvature.curvature B x i j))
        (smooth_covariantCoefficients B hB _ (CoordinateCovariant.contDiff_curvature B hB i j))‖ :=
  norm_covariant _ _ _ _ _ _

theorem hasCovariantGradient (hr : 0 < r)
    (D E : Lp (CoefficientFiber rank) 2 μₓ)
    (hD : WeakGradient (ball c r) R D) (hE : WeakGradient (ball c r) S E) (i j : Fin 4) :
    HasCovariantGradient (ball c r)
      (SobolevConnectionGauge.gauged (SmoothConnectionGauge.gauged B hB R D hR) S E hS)
      (fun x => TensorCurvatureTransfer.conjugate S (SmoothConnectionGauge.gaugedCurvature B hB R hR) hS x i j)
      (derivative B hB R S hR hS i j) := by
  have hw := WeakOrthogonalProduct.weakGradient R S hR hS hr D E hD hE
  have h := curvature_hasCovariantGradient hr B hB (WeakOrthogonalProduct.value R S hS)
    (WeakOrthogonalProduct.gradient R S hR hS D E) hw
    (WeakOrthogonalProduct.orthogonal R S hR hS) i j
  change HasCovariantGradient (ball c r)
    (SobolevConnectionGauge.gauged (SobolevConnectionGauge.gauged (SmoothConnectionGauge.valueLp c r B hB) R D hR) S E hS)
    (fun x => TensorCurvatureTransfer.conjugate S
      (TensorCurvatureTransfer.conjugate R (SmoothConnectionGauge.curvatureLp c r B hB) hR) hS x i j)
    (derivative B hB R S hR hS i j)
  rw [WeakGaugeComposition.gauged_compose R S hR hS,
    WeakGaugeComposition.conjugate_compose R S hR hS]
  exact h

theorem exists_weakGradient (hr : 0 < r)
    (D E : Lp (CoefficientFiber rank) 2 μₓ)
    (hD : WeakGradient (ball c r) R D) (hE : WeakGradient (ball c r) S E) (i j : Fin 4) :
    ∃ H : Lp (CoefficientFiber rank) 2 μₓ,
      WeakGradient (ball c r)
        (fun x => TensorCurvatureTransfer.conjugate S (SmoothConnectionGauge.gaugedCurvature B hB R hR) hS x i j) H ∧
      ∀ᵐ x ∂μₓ, H x + coefficientBracket
        (SobolevConnectionGauge.gauged (SmoothConnectionGauge.gauged B hB R D hR) S E hS x)
        (TensorCurvatureTransfer.conjugate S (SmoothConnectionGauge.gaugedCurvature B hB R hR) hS x i j) =
          derivative B hB R S hR hS i j x := by
  have hw := WeakOrthogonalProduct.weakGradient R S hR hS hr D E hD hE
  have h := curvature_exists_weakGradient hr B hB (WeakOrthogonalProduct.value R S hS)
    (WeakOrthogonalProduct.gradient R S hR hS D E) hw
    (WeakOrthogonalProduct.orthogonal R S hR hS) i j
  change ∃ H : Lp (CoefficientFiber rank) 2 μₓ,
    WeakGradient (ball c r) (fun x => TensorCurvatureTransfer.conjugate S
      (TensorCurvatureTransfer.conjugate R (SmoothConnectionGauge.curvatureLp c r B hB) hR) hS x i j) H ∧
    ∀ᵐ x ∂μₓ, H x + coefficientBracket
      (SobolevConnectionGauge.gauged (SobolevConnectionGauge.gauged (SmoothConnectionGauge.valueLp c r B hB) R D hR) S E hS x)
      (TensorCurvatureTransfer.conjugate S
        (TensorCurvatureTransfer.conjugate R (SmoothConnectionGauge.curvatureLp c r B hB) hR) hS x i j) =
        derivative B hB R S hR hS i j x
  rw [WeakGaugeComposition.gauged_compose R S hR hS,
    WeakGaugeComposition.conjugate_compose R S hR hS]
  exact h

end
end YangMillsUniqueness.Gauge.SmoothOrbitCovariant
