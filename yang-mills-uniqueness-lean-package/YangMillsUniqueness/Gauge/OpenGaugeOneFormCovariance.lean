import YangMillsUniqueness.Gauge.OpenGaugeTestCovariance
import YangMillsUniqueness.Spatial.BoundedTestCovariantTensor
import YangMillsUniqueness.Gauge.TensorCurvatureTransfer

/-! The full covariant exterior tensor of the same rough-gauge-pulled
one-form test is the actual conjugate of its original tensor, with equal
L2 norm. All classes are identified with their displayed literal fields;
the physical connection is only L2 and is not differentiated. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeOneFormCovariance
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

theorem raw_covariant_identity {s : MatrixFiber rank} (hs : s*MatrixFiber.transpose s=1)
    (d a v w : MatrixFiber rank) :
    (MatrixFiber.transpose s*w*s-⁅MatrixFiber.transpose s*d,MatrixFiber.transpose s*v*s⁆)+
      ⁅MatrixFiber.transpose s*d+MatrixFiber.transpose s*a*s,MatrixFiber.transpose s*v*s⁆ =
        MatrixFiber.transpose s*(w+⁅a,v⁆)*s := by
  have hadd (a b v : MatrixFiber rank) : ⁅a+b,v⁆ = ⁅a,v⁆+⁅b,v⁆ := by
    simp only [Ring.lie_def,add_mul,mul_add]
    noncomm_ring
  rw [hadd,OpenGaugeTestCovariance.bracket_conjugate hs,mul_add,add_mul]
  abel

theorem covariance
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (f : Domain → CoefficientFiber rank)
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure U))
    (L : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U))
    (E : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure U))
    (hP : P =ᵐ[domainMeasure U] f)
    (hL : L =ᵐ[domainMeasure U] fun x => WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2
      (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1))))
    (hE : ∀ j, E j =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawGradient S D (fun x => f x j))
    (hχ : χ =ᵐ[domainMeasure U] fun x => GaugeForcing.action (S x) (S x) (f x))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    BoundedTestCovariantTensor.full (domainMeasure U) (HilbertArrayLp.assemble (domainMeasure U) 2 E)
      (OpenGaugeTestCovariance.transformedConnection S D hS A) χ =
      TensorCurvatureTransfer.conjugate S (BoundedTestCovariantTensor.full (domainMeasure U) L A P) hS := by
  apply Lp.ext
  filter_upwards [BoundedTestCovariantTensor.full_ae (domainMeasure U) (HilbertArrayLp.assemble (domainMeasure U) 2 E)
      (OpenGaugeTestCovariance.transformedConnection S D hS A) χ,
    BoundedTestCovariantTensor.full_ae (domainMeasure U) L A P,
    TensorCurvatureTransfer.conjugate_ae S (BoundedTestCovariantTensor.full (domainMeasure U) L A P) hS,
    HilbertArrayLp.assemble_ae (domainMeasure U) 2 E,ae_all_iff.mpr hE,hχ,hP,hL,
    OpenGaugeTestCovariance.transformedConnection_ae S D hS A,hS] with x ht hs hc ha he hχx hPx hLx hAx ho
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  rw [ht i j,hc,TensorCurvatureTransfer.action_apply,hs i j,ha,hLx,hPx,hχx,hAx i,hAx j]
  simp only [PiLp.toLp_apply,GaugeForcing.action_apply]
  rw [he j,he i]
  dsimp only [OpenWeakGaugeConjugation.rawGradient,OpenWeakGaugeConjugation.rawValue,PiLp.toLp_apply]
  have hi := raw_covariant_identity ho (D x i) (A x i) (f x j)
    (fderiv ℝ (fun y => f y j) x (EuclideanSpace.single i 1))
  have hj := raw_covariant_identity ho (D x j) (A x j) (f x i)
    (fderiv ℝ (fun y => f y i) x (EuclideanSpace.single j 1))
  calc
    _ = ((MatrixFiber.transpose (S x)*fderiv ℝ (fun y => f y j) x (EuclideanSpace.single i 1)*S x-
          ⁅MatrixFiber.transpose (S x)*D x i,MatrixFiber.transpose (S x)*f x j*S x⁆)+
          ⁅MatrixFiber.transpose (S x)*D x i+MatrixFiber.transpose (S x)*A x i*S x,
            MatrixFiber.transpose (S x)*f x j*S x⁆)-
        ((MatrixFiber.transpose (S x)*fderiv ℝ (fun y => f y i) x (EuclideanSpace.single j 1)*S x-
          ⁅MatrixFiber.transpose (S x)*D x j,MatrixFiber.transpose (S x)*f x i*S x⁆)+
          ⁅MatrixFiber.transpose (S x)*D x j+MatrixFiber.transpose (S x)*A x j*S x,
            MatrixFiber.transpose (S x)*f x i*S x⁆) := by abel
    _ = MatrixFiber.transpose (S x)*(fderiv ℝ (fun y => f y j) x (EuclideanSpace.single i 1)+⁅A x i,f x j⁆)*S x-
        MatrixFiber.transpose (S x)*(fderiv ℝ (fun y => f y i) x (EuclideanSpace.single j 1)+⁅A x j,f x i⁆)*S x := by rw [hi,hj]
    _ = _ := by simp only [mul_sub,sub_mul,mul_add,add_mul]; abel

end
end YangMillsUniqueness.Gauge.OpenGaugeOneFormCovariance
