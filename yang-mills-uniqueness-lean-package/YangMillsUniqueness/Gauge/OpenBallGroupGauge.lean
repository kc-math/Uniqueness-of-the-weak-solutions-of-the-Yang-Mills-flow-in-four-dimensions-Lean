import YangMillsUniqueness.Spatial.OpenBallRestriction
import YangMillsUniqueness.Gauge.SobolevGroupGauge
import YangMillsUniqueness.Gauge.OpenInverseGauge

/-! Restrict one actual open-domain W1,2 proper-group gauge to an
interior ball. Its actual affine action agrees with restriction of the
open-domain action. The constructed inverse gauge gives the restriction
of the actual inverse-frame connection. -/

namespace YangMillsUniqueness.Gauge.OpenBallGroupGauge
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} {c : Domain} {r : ℝ}
  (G : ClosedMatrixGroup rank) (hBU : ball c r ⊆ U)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
  (hw : WeakGradient U S D) (hG : ∀ᵐ x ∂domainMeasure U, S x ∈ G.carrier)

def data : SobolevGroupGauge.Data G c r where
  value := ⟨OpenBallRestriction.map hBU 2 S,by
    filter_upwards [OpenBallRestriction.map_ae hBU 2 S,OpenBallRestriction.transfer_ae hBU hG] with x he hg
    rwa [he]⟩
  derivative := OpenBallRestriction.map hBU 2 D
  weak_gradient := OpenBallRestriction.weakGradient hBU S D hw

theorem value_ae : (data G hBU S D hw hG).value.val =ᵐ[domainMeasure (ball c r)] S :=
  OpenBallRestriction.map_ae hBU 2 S

theorem derivative_ae : (data G hBU S D hw hG).derivative =ᵐ[domainMeasure (ball c r)] D :=
  OpenBallRestriction.map_ae hBU 2 D

theorem gauged_restrict (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    (data G hBU S D hw hG).gauged (OpenBallRestriction.map hBU 2 A)=
      OpenBallRestriction.map hBU 2 (OpenGaugeTestCovariance.transformedConnection S D
        (hG.mono fun x hx => G.orthogonal (S x) hx) A) := by
  apply Lp.ext
  filter_upwards [SobolevGroupGauge.Data.gauged_ae (data G hBU S D hw hG) (OpenBallRestriction.map hBU 2 A),
    OpenBallRestriction.map_ae hBU 2 (OpenGaugeTestCovariance.transformedConnection S D
      (hG.mono fun x hx => G.orthogonal (S x) hx) A),
    OpenBallRestriction.transfer_ae hBU (OpenGaugeTestCovariance.transformedConnection_ae S D
      (hG.mono fun x hx => G.orthogonal (S x) hx) A),
    value_ae G hBU S D hw hG,derivative_ae G hBU S D hw hG,OpenBallRestriction.map_ae hBU 2 A]
      with x hg hr ha hv hd hA
  apply PiLp.ext
  intro i
  rw [hg i,hr,ha i,hv,hd,hA]

def inverse : SobolevGroupGauge.Data G c r :=
  data G hBU (FixedOrthogonalConjugationInverse.inverseValue S) (OpenInverseGauge.gradient D)
    (OpenInverseGauge.weakGradient S D hw) (OpenInverseGauge.inverse_mem_group G S hG)

theorem inverse_gauged_restrict (hU : IsOpen U) (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    (inverse G hBU S D hw hG).gauged (OpenBallRestriction.map hBU 2 A)=
      OpenBallRestriction.map hBU 2 (OpenGaugeConnectionPreimage.connection S D
        (hG.mono fun x hx => G.orthogonal (S x) hx) A) := by
  have he := gauged_restrict G hBU (FixedOrthogonalConjugationInverse.inverseValue S)
    (OpenInverseGauge.gradient D) (OpenInverseGauge.weakGradient S D hw)
    (OpenInverseGauge.inverse_mem_group G S hG) A
  rw [OpenInverseGauge.gauged_eq_preimage hU S D hw
    (hG.mono fun x hx => G.orthogonal (S x) hx) A] at he
  exact he

end
end YangMillsUniqueness.Gauge.OpenBallGroupGauge
