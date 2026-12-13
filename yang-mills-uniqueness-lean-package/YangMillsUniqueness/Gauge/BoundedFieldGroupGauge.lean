import YangMillsUniqueness.Gauge.SobolevGroupGauge
import YangMillsUniqueness.Spatial.BoundedCriticalFieldAlgebra
import YangMillsUniqueness.Gauge.SmoothConnectionGaugeData

/-!
# Faithful weak gauges from bounded critical and smooth fields

The actual bounded W1,4 field is lowered faithfully, retaining the genuine
weak gradient. Smooth fields are realized by their actual coordinate
derivatives. The resulting weak gauge action is the classical spatial
gauge transform on every smooth physical connection.
-/

namespace YangMillsUniqueness.Gauge.BoundedFieldGroupGauge
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment BoundedCriticalFieldAlgebra
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (c : Domain) {r : ℝ} (G : ClosedMatrixGroup rank)

def ofField (S : BoundedCriticalH1Multiplier.Field rank c r)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S.value x ∈ G.carrier) : SobolevGroupGauge.Data G c r where
  value := ⟨valueTwo c S,by
    filter_upwards [valueTwo_ae c S,hS] with x he hG
    exact he.symm ▸ hG⟩
  derivative := gradientTwo c S
  weak_gradient := weak_gradient_two c S

def ofSmooth (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q)
    (hG : ∀ x, Q x ∈ G.carrier) : SobolevGroupGauge.Data G c r :=
  ofField c G (BoundedCriticalFieldAlgebra.ofSmooth c Q hQ) (by
    filter_upwards [ofSmooth_value_ae (r := r) c Q hQ] with x hx
    rw [hx]
    exact hG x)

theorem ofSmooth_value_ae (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q)
    (hG : ∀ x, Q x ∈ G.carrier) :
    (ofSmooth (r := r) c G Q hQ hG).value.val =ᵐ[domainMeasure (ball c r)] Q :=
  (valueTwo_ae c _).trans (BoundedCriticalFieldAlgebra.ofSmooth_value_ae c Q hQ)

theorem ofSmooth_derivative_ae (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q)
    (hG : ∀ x, Q x ∈ G.carrier) :
    (ofSmooth (r := r) c G Q hQ hG).derivative =ᵐ[domainMeasure (ball c r)] BallPoincare.coordinateGradient Q :=
  (gradientTwo_ae c _).trans (BoundedCriticalFieldAlgebra.ofSmooth_gradient_ae c Q hQ)

theorem gauged_ae (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q) (hG : ∀ x, Q x ∈ G.carrier) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      (ofSmooth c G Q hQ hG).gauged (SmoothConnectionGauge.valueLp c r A hA) x i =
        CoordinateGauge.orthogonalGaugeTransform A Q x i := by
  filter_upwards [(ofSmooth c G Q hQ hG).gauged_ae (SmoothConnectionGauge.valueLp c r A hA),
    ofSmooth_value_ae c G Q hQ hG,ofSmooth_derivative_ae c G Q hQ hG,
    SmoothConnectionGauge.valueLp_ae c r A hA] with x hg hv hd ha
  intro i
  rw [hg i,hv,hd,ha]
  exact add_comm _ _

end
end YangMillsUniqueness.Gauge.BoundedFieldGroupGauge
