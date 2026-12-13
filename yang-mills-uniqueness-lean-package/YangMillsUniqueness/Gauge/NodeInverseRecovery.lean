import YangMillsUniqueness.Gauge.GaugeNodeAssembly
import YangMillsUniqueness.Gauge.OpenInverseGauge

/-! The inverse proper weak gauge of an actual Coulomb node recovers
its physical connection. This uses the node's literal first-order weak
equation, with no physical H1 assumption or extra inverse-action premise. -/

namespace YangMillsUniqueness.Gauge.NodeInverseRecovery
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (P : DiscreteRelativeGenerator.Node G b r)

private theorem recover {K : Type*} [Ring K] (s t d a A : K) (hst : s*t=1) (hd : d=s*a-A*s) :
    s*a*t-d*t=A := by
  rw [hd,sub_mul,mul_assoc A s t,hst,mul_one]
  abel

theorem preimage_connection :
    OpenGaugeConnectionPreimage.connection P.gauge.val P.derivative P.orthogonal.property P.connection.two=P.physical := by
  apply Lp.ext
  filter_upwards [OpenGaugeConnectionPreimage.connection_ae P.gauge.val P.derivative P.orthogonal.property P.connection.two,
    P.derivative_ae,P.orthogonal.property] with x hp hd ho
  apply PiLp.ext
  intro j
  rw [hp j]
  exact recover _ _ _ _ _ ho (hd j)

theorem inverse_gauged_connection :
    OpenGaugeTestCovariance.transformedConnection
      (FixedOrthogonalConjugationInverse.inverseValue P.gauge.val) (OpenInverseGauge.gradient P.derivative)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal P.gauge.val P.orthogonal.property) P.connection.two=P.physical := by
  rw [OpenInverseGauge.gauged_eq_preimage isOpen_ball P.gauge.val P.derivative P.weak_gradient P.orthogonal.property,
    preimage_connection P]

theorem forward_gauged_connection :
    OpenGaugeTestCovariance.transformedConnection P.gauge.val P.derivative P.orthogonal.property P.physical=P.connection.two := by
  apply Lp.ext
  filter_upwards [OpenGaugeTestCovariance.transformedConnection_ae P.gauge.val P.derivative P.orthogonal.property P.physical,
    (GaugeNodeAssembly.ofNode P).gauged_ae P.physical] with x hp hq
  have he := GaugeNodeAssembly.ofNode_gauged P
  rw [he] at hq
  apply PiLp.ext
  intro j
  exact (hp j).trans (hq j).symm

end
end YangMillsUniqueness.Gauge.NodeInverseRecovery
