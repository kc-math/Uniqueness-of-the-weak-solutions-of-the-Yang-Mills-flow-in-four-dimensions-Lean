import YangMillsUniqueness.Gauge.WeakGaugeComposition
import YangMillsUniqueness.Spatial.WeakCurvatureUniqueness

/-!
# Curvature for rough connections with a smooth weak-gauge representative

Composition of actual W1,2 orthogonal gauges extends curvature covariance
to the weak gauge orbit of smooth connections. The original L2 physical
connection need not be H1. A gauge to a smooth representative is an
explicit structural input; realizing Struwe's geometric theorem and its
time regularity is still separate from this local Euclidean result.
-/

namespace YangMillsUniqueness.Gauge.SmoothOrbitCurvature

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakExterior
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem weakCurvature_gauged (hr : 0 < r)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (R S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) R D) (hE : WeakGradient (ball c r) S E)
    (hR : ∀ᵐ x ∂domainMeasure (ball c r), R x*MatrixFiber.transpose (R x) = 1)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x) = 1) :
    WeakCurvature (ball c r) (SobolevConnectionGauge.gauged (SmoothConnectionGauge.gauged B hB R D hR) S E hS)
      (TensorCurvatureTransfer.conjugate S (SmoothConnectionGauge.gaugedCurvature B hB R hR) hS) := by
  have hw := WeakOrthogonalProduct.weakGradient R S hR hS hr D E hD hE
  have h := SmoothConnectionGauge.weakCurvature_gauged hr B hB (WeakOrthogonalProduct.value R S hS)
    (WeakOrthogonalProduct.gradient R S hR hS D E) hw (WeakOrthogonalProduct.orthogonal R S hR hS)
  change WeakCurvature (ball c r)
    (SobolevConnectionGauge.gauged (SobolevConnectionGauge.gauged (SmoothConnectionGauge.valueLp c r B hB) R D hR) S E hS)
    (TensorCurvatureTransfer.conjugate S (TensorCurvatureTransfer.conjugate R
      (SmoothConnectionGauge.curvatureLp c r B hB) hR) hS)
  rw [WeakGaugeComposition.gauged_compose R S hR hS,
    WeakGaugeComposition.conjugate_compose R S hR hS]
  exact h

/-- An actual weak orthogonal gauge to a smooth representative constructs
the unique physical L2 curvature and proves covariance under every further
W1,2 orthogonal gauge. No H1 regularity of the original connection occurs
in the hypotheses. -/
theorem exists_curvature_covariance_of_smooth_image (hr : 0 < r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (R : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) R D)
    (hR : ∀ᵐ x ∂domainMeasure (ball c r), R x*MatrixFiber.transpose (R x) = 1)
    (himage : SobolevConnectionGauge.gauged A R D hR = SmoothConnectionGauge.valueLp c r B hB) :
    ∃ F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)),
      WeakCurvature (ball c r) A F ∧ ‖F‖ = ‖SmoothConnectionGauge.curvatureLp c r B hB‖ ∧
      (∀ K : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)),
        WeakCurvature (ball c r) A K → K = F) ∧
      ∀ (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
        (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
        (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x) = 1),
        WeakGradient (ball c r) S E →
          WeakCurvature (ball c r) (SobolevConnectionGauge.gauged A S E hS)
            (TensorCurvatureTransfer.conjugate S F hS) := by
  let T := WeakOrthogonalTangent.transposeValue R
  let H := WeakOrthogonalTangent.transposeGradient D
  let hT := WeakGaugeComposition.inverse_orthogonal R hR
  have hwT : WeakGradient (ball c r) T H := WeakOrthogonalTangent.weakGradient_transpose R D hw
  have ha : A = SmoothConnectionGauge.gauged B hB T H hT := by
    have hi := WeakGaugeComposition.gauged_inverse R hR hr A D hw
    rw [himage] at hi
    exact hi.symm
  let F := SmoothConnectionGauge.gaugedCurvature B hB T hT
  have hcurv : WeakCurvature (ball c r) A F := by
    rw [ha]
    exact SmoothConnectionGauge.weakCurvature_gauged hr B hB T H hwT hT
  refine ⟨F, hcurv, SmoothConnectionGauge.norm_gaugedCurvature B hB T hT,
    fun K hK => weakCurvature_unique A K F hK hcurv, ?_⟩
  intro S E hS hE
  rw [ha]
  exact weakCurvature_gauged hr B hB T S H E hwT hE hT hS

end
end YangMillsUniqueness.Gauge.SmoothOrbitCurvature
