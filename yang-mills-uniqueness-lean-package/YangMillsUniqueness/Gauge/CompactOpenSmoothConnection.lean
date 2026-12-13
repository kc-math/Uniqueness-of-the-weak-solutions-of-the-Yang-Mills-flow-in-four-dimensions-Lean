import YangMillsUniqueness.Spatial.CompactClosureContinuousLp
import YangMillsUniqueness.Gauge.OpenSmoothGaugeCurvature

/-! Construct the actual smooth connection and curvature classes on
an open finite patch with compact closure. Their pointwise identities
and rough-gauge distributional covariance follow without Lp premises. -/

namespace YangMillsUniqueness.Gauge.CompactOpenSmoothConnection
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment WeakExterior
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
  (hU : IsOpen U) (hK : IsCompact (closure U))
  (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))

def value : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  CompactClosureContinuousLp.value hU.measurableSet hK 2 (SmoothConnectionGauge.valueField B)
    (SmoothConnectionGauge.continuous_valueField B hB)

def curvature : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U) :=
  CompactClosureContinuousLp.value hU.measurableSet hK 2 (SmoothConnectionGauge.curvatureField B)
    (SmoothConnectionGauge.continuous_curvatureField B hB)

theorem value_ae : value hU hK B hB =ᵐ[domainMeasure U] SmoothConnectionGauge.valueField B :=
  CompactClosureContinuousLp.value_ae hU.measurableSet hK 2 _ _

theorem curvature_ae : curvature hU hK B hB =ᵐ[domainMeasure U] SmoothConnectionGauge.curvatureField B :=
  CompactClosureContinuousLp.value_ae hU.measurableSet hK 2 _ _

theorem weakCurvature : WeakCurvature U (value hU hK B hB) (curvature hU hK B hB) :=
  (OpenSmoothGaugeCurvature.weakCurvature_smooth B hB).congr
    (value_ae hU hK B hB).symm (curvature_ae hU hK B hB).symm

theorem weakCurvature_gauged
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1) :
    WeakCurvature U (OpenGaugeTestCovariance.transformedConnection S D hS (value hU hK B hB))
      (TensorCurvatureTransfer.conjugate S (curvature hU hK B hB) hS) :=
  OpenSmoothGaugeCurvature.weakCurvature_gauged hU B hB _ _
    (value_ae hU hK B hB) (curvature_ae hU hK B hB) S D hw hS

end
end YangMillsUniqueness.Gauge.CompactOpenSmoothConnection
