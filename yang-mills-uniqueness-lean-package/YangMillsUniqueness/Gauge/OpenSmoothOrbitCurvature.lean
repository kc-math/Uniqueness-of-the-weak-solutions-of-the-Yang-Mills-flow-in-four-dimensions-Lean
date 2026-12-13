import YangMillsUniqueness.Gauge.CompactOpenSmoothConnection
import YangMillsUniqueness.Gauge.OpenInverseGauge
import YangMillsUniqueness.Spatial.OpenWeakCurvatureUniqueness

/-! Identify the actual transformed curvature when the constructed
inverse gauge has a smooth representative. The physical connection is
only L2 with its literal weak curvature equation. The smooth-image
identity is structural data; no physical H1 or curvature-covariance
contract is assumed. -/

namespace YangMillsUniqueness.Gauge.OpenSmoothOrbitCurvature
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment WeakExterior
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem curvature_identified (hU : IsOpen U) (hK : IsCompact (closure U))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)) (hF : WeakCurvature U A F)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (hImage : OpenGaugeConnectionPreimage.connection S D hS A=CompactOpenSmoothConnection.value hU hK B hB) :
    F=TensorCurvatureTransfer.conjugate S (CompactOpenSmoothConnection.curvature hU hK B hB) hS := by
  have hA := OpenGaugeConnectionPreimage.transformed_connection S D hS A
  rw [hImage] at hA
  have hc := CompactOpenSmoothConnection.weakCurvature_gauged hU hK B hB S D hw hS
  rw [hA] at hc
  exact weakCurvature_unique_open U hU A F _ hF hc

theorem transformed_curvature_identified (hU : IsOpen U) (hK : IsCompact (closure U))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)) (hF : WeakCurvature U A F)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (hImage : OpenGaugeConnectionPreimage.connection S D hS A=CompactOpenSmoothConnection.value hU hK B hB) :
    FixedOrthogonalConjugationInverse.tensor S hS F=CompactOpenSmoothConnection.curvature hU hK B hB := by
  rw [curvature_identified hU hK A F hF S D hw hS B hB hImage]
  apply Lp.ext
  filter_upwards [TensorCurvatureTransfer.conjugate_ae (FixedOrthogonalConjugationInverse.inverseValue S)
      (TensorCurvatureTransfer.conjugate S (CompactOpenSmoothConnection.curvature hU hK B hB) hS)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS),
    TensorCurvatureTransfer.conjugate_ae S (CompactOpenSmoothConnection.curvature hU hK B hB) hS,
    FixedOrthogonalConjugationInverse.inverseValue_ae S,hS] with x ho hi ht hs
  change FixedOrthogonalConjugationInverse.tensor S hS
    (TensorCurvatureTransfer.conjugate S (CompactOpenSmoothConnection.curvature hU hK B hB) hS) x=_ at ho
  rw [ho,hi,ht]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  simp only [TensorCurvatureTransfer.action_apply,MatrixFiber.transpose_transpose]
  calc
    _ = (S x*MatrixFiber.transpose (S x))*(CompactOpenSmoothConnection.curvature hU hK B hB x i j)*
        (S x*MatrixFiber.transpose (S x)) := by simp only [mul_assoc]
    _ = _ := by rw [hs,one_mul,mul_one]

theorem weakCurvature_preimage (hU : IsOpen U) (hK : IsCompact (closure U))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)) (hF : WeakCurvature U A F)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (hImage : OpenGaugeConnectionPreimage.connection S D hS A=CompactOpenSmoothConnection.value hU hK B hB) :
    WeakCurvature U (OpenGaugeConnectionPreimage.connection S D hS A)
      (FixedOrthogonalConjugationInverse.tensor S hS F) := by
  rw [hImage,transformed_curvature_identified hU hK A F hF S D hw hS B hB hImage]
  exact CompactOpenSmoothConnection.weakCurvature hU hK B hB

end
end YangMillsUniqueness.Gauge.OpenSmoothOrbitCurvature
