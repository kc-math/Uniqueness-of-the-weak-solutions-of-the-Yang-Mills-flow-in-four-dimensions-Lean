import YangMillsUniqueness.Gauge.SobolevGroupGauge
import YangMillsUniqueness.Spatial.WeakCurvatureUniqueness

/-! Curvature covariance for an L2 connection with an actual H1 weak-gauge
image. Inverting the retained W1,2 orthogonal gauge reduces to the proved
H1 covariance theorem. The original connection is not assumed H1, and
the image need not be smooth. -/

namespace YangMillsUniqueness.Gauge.H1OrbitCurvature
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakExterior
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem weakCurvature_gauged (hr : 0<r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (R S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E H : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hE : WeakGradient (ball c r) R E) (hH : WeakGradient (ball c r) S H)
    (hR : ∀ᵐ x ∂domainMeasure (ball c r), R x*MatrixFiber.transpose (R x)=1)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x)=1) :
    WeakCurvature (ball c r)
      (SobolevConnectionGauge.gauged (SobolevConnectionGauge.gauged
        (WeakConnectionSobolev.valueTwo q) R E hR) S H hS)
      (TensorCurvatureTransfer.conjugate S (TensorCurvatureTransfer.conjugate R
        (WeakConnectionSobolev.curvature c hr q D hq) hR) hS) := by
  rw [WeakGaugeComposition.gauged_compose R S hR hS,
    WeakGaugeComposition.conjugate_compose R S hR hS]
  exact SobolevConnectionGauge.weakCurvature_gauged hr q D hq
    (WeakOrthogonalProduct.value R S hS) (WeakOrthogonalProduct.gradient R S hR hS E H)
    (WeakOrthogonalProduct.weakGradient R S hR hS hr E H hE hH)
    (WeakOrthogonalProduct.orthogonal R S hR hS)

/-- The physical curvature and its covariance under every further weak
orthogonal gauge are constructed from an actual H1 image. -/
theorem exists_curvature_covariance_of_h1_image (hr : 0<r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (R : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hE : WeakGradient (ball c r) R E)
    (hR : ∀ᵐ x ∂domainMeasure (ball c r), R x*MatrixFiber.transpose (R x)=1)
    (himage : SobolevConnectionGauge.gauged A R E hR=WeakConnectionSobolev.valueTwo q) :
    ∃ F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)),
      WeakCurvature (ball c r) A F ∧
      ‖F‖=‖WeakConnectionSobolev.curvature c hr q D hq‖ ∧
      (∀ K : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)),
        WeakCurvature (ball c r) A K → K=F) ∧
      ∀ (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
        (H : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
        (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x)=1),
        WeakGradient (ball c r) S H →
        WeakCurvature (ball c r) (SobolevConnectionGauge.gauged A S H hS)
          (TensorCurvatureTransfer.conjugate S F hS) := by
  let T := WeakOrthogonalTangent.transposeValue R
  let H := WeakOrthogonalTangent.transposeGradient E
  let hT := WeakGaugeComposition.inverse_orthogonal R hR
  have hwT : WeakGradient (ball c r) T H := WeakOrthogonalTangent.weakGradient_transpose R E hE
  have ha : A=SobolevConnectionGauge.gauged (WeakConnectionSobolev.valueTwo q) T H hT := by
    have hi := WeakGaugeComposition.gauged_inverse R hR hr A E hE
    rw [himage] at hi
    exact hi.symm
  let F := TensorCurvatureTransfer.conjugate T (WeakConnectionSobolev.curvature c hr q D hq) hT
  have hF : WeakCurvature (ball c r) A F := by
    rw [ha]
    exact SobolevConnectionGauge.weakCurvature_gauged hr q D hq T H hwT hT
  refine ⟨F,hF,TensorCurvatureTransfer.norm_conjugate T _ hT,
    fun K hK => weakCurvature_unique A K F hK hF,?_⟩
  intro S L hS hL
  rw [ha]
  exact weakCurvature_gauged hr q D hq T S H L hwT hL hT hS

/-- An already admitted physical curvature equals the canonical curvature
of the H1 image after the literal orthogonal conjugation. -/
theorem curvature_of_h1_image {G : ClosedMatrixGroup rank} (hr : 0<r)
    (R : SobolevGroupGauge.Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : WeakCurvature (ball c r) A F)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (himage : R.gauged A=WeakConnectionSobolev.valueTwo q) :
    TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal=
      WeakConnectionSobolev.curvature c hr q D hq := by
  obtain ⟨F₀,_hF₀,_hnorm,hunique,hcov⟩ :=
    exists_curvature_covariance_of_h1_image hr A q D hq R.value.val R.derivative
      R.weak_gradient R.orthogonal himage
  have hFF₀ := hunique F hF
  have htrans := hcov R.value.val R.derivative R.orthogonal R.weak_gradient
  change WeakCurvature (ball c r) (R.gauged A)
    (TensorCurvatureTransfer.conjugate R.value.val F₀ R.orthogonal) at htrans
  rw [himage,← hFF₀] at htrans
  exact weakCurvature_unique _ _ _ htrans (WeakConnectionSobolev.weakCurvature c hr q D hq)

/-- Conversely, identifying the conjugate of a proposed physical L2
tensor with the H1 image curvature proves the physical weak equation.
This is useful after chart transport, where the tensor is already
constructed with its actual Jacobian factors. -/
theorem weakCurvature_of_h1_image {G : ClosedMatrixGroup rank} (hr : 0<r)
    (R : SobolevGroupGauge.Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (himage : R.gauged A=WeakConnectionSobolev.valueTwo q)
    (hFimage : TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal=
      WeakConnectionSobolev.curvature c hr q D hq) :
    WeakCurvature (ball c r) A F := by
  obtain ⟨K,hK,_hnorm,_hunique,_hcov⟩ :=
    exists_curvature_covariance_of_h1_image hr A q D hq R.value.val R.derivative
      R.weak_gradient R.orthogonal himage
  have hKC := curvature_of_h1_image hr R A K hK q D hq himage
  have hzero : FixedOrthogonalConjugation.tensorL R.value.val R.orthogonal (K-F)=0 := by
    rw [map_sub,FixedOrthogonalConjugation.tensorL_apply,
      FixedOrthogonalConjugation.tensorL_apply,hKC,hFimage,sub_self]
  have hn : ‖K-F‖=0 := by
    rw [← TensorCurvatureTransfer.norm_conjugate R.value.val (K-F) R.orthogonal]
    change ‖FixedOrthogonalConjugation.tensorL R.value.val R.orthogonal (K-F)‖=0
    rw [hzero,norm_zero]
  have hKF : K=F := sub_eq_zero.mp (norm_eq_zero.mp hn)
  rwa [← hKF]

end
end YangMillsUniqueness.Gauge.H1OrbitCurvature
