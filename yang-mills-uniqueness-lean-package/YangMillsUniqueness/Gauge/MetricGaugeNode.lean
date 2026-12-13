import YangMillsUniqueness.Gauge.H1GaugeActionRegularity
import YangMillsUniqueness.Spatial.H1MetricGaugeAction

/-! An actual H1/L4 metric Coulomb representative, its physical H1
source and the same proper-group Sobolev gauge are retained together.
The actual action identity derives first-order and W2,2 gauge regularity
and identifies the representative's canonical curvature. This packages
constructed witnesses; no arbitrary-input small gauge existence is claimed. -/

namespace YangMillsUniqueness.Gauge.MetricGaugeNode
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakExterior
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {r : ℝ} {B : Fin 4 → Fin 4 → Domain → ℝ}

structure Data (G : ClosedMatrixGroup rank) (r : ℝ) (B : Fin 4 → Fin 4 → Domain → ℝ) where
  physicalValues : Values (rank := rank) (0 : Domain) r
  physicalGradient : Gradients (rank := rank) (0 : Domain) r
  physical_weak : ∀ i, WeakGradient (ball (0 : Domain) r) (physicalValues i) (physicalGradient i)
  target : H1MetricGaugeAction.Representative rank r B
  gauge : SobolevGroupGauge.Data G (0 : Domain) r
  action : gauge.gauged (WeakConnectionSobolev.valueTwo physicalValues)=target.two

namespace Data
variable {G : ClosedMatrixGroup rank} (d : Data G r B) (hr : 0<r)

def physicalFour : Lp (CoefficientFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) :=
  WeakConnectionSobolev.valueFour 0 hr d.physicalValues d.physicalGradient d.physical_weak

def physicalCurvature : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  WeakConnectionSobolev.curvature 0 hr d.physicalValues d.physicalGradient d.physical_weak

theorem canonical_four_eq :
    WeakConnectionSobolev.valueFour 0 hr d.target.values d.target.gradient d.target.weak_gradient=d.target.four :=
  Lp.ext ((WeakConnectionSobolev.valueFour_ae 0 hr d.target.values d.target.gradient d.target.weak_gradient).trans
    d.target.four_ae.symm)

theorem first_order : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
    d.gauge.derivative x i=d.gauge.value.val x*d.target.values i x-
      d.physicalValues i x*d.gauge.value.val x := by
  filter_upwards [H1GaugeActionRegularity.firstOrder_of_action d.gauge _ _ d.action,
    WeakConnectionSobolev.valueTwo_ae d.physicalValues,d.target.two_ae] with x he hA ha
  intro i
  have hi := he i
  rw [hA,ha] at hi
  exact hi

theorem exists_secondWeakGradient :
    ∃ (F : Lp (CoefficientFiber rank) 4 (domainMeasure (ball (0 : Domain) r)))
      (H : Gradients (rank := rank) (0 : Domain) r),
      F =ᵐ[domainMeasure (ball (0 : Domain) r)] d.gauge.derivative ∧
      ‖F‖≤‖d.target.four‖+‖physicalFour d hr‖ ∧
      (∀ i, WeakGradient (ball (0 : Domain) r) (fun x => d.gauge.derivative x i) (H i)) ∧
      (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i j,
        H i x j=(d.gauge.derivative x j*d.target.values i x+d.gauge.value.val x*d.target.gradient i x j)-
          (d.physicalGradient i x j*d.gauge.value.val x+d.physicalValues i x*d.gauge.derivative x j)) ∧
      ‖HilbertCurvature.gradientTensor H‖≤
        2*(‖d.target.tensor‖+‖HilbertCurvature.gradientTensor d.physicalGradient‖)+
        4*(‖d.target.four‖+‖physicalFour d hr‖)^2 := by
  obtain ⟨F,H,hF,hbound,hweak,hformula,hH⟩ := H1GaugeActionRegularity.exists_secondWeakGradient_of_action hr
    d.physicalValues d.target.values d.physicalGradient d.target.gradient d.physical_weak d.target.weak_gradient
    d.gauge d.action
  refine ⟨F,H,hF,?_,hweak,hformula,?_⟩
  · simpa only [physicalFour,canonical_four_eq d hr] using hbound
  · simpa only [physicalFour,H1MetricGaugeAction.Representative.tensor,canonical_four_eq d hr] using hH

theorem curvature_eq : d.target.curvature=TensorCurvatureTransfer.conjugate d.gauge.value.val
    (physicalCurvature d hr) d.gauge.orthogonal :=
  H1GaugeActionRegularity.curvature_eq_of_action hr d.physicalValues d.physicalGradient d.physical_weak
    d.gauge d.target.two d.action d.target.curvature (d.target.weak_curvature hr)

theorem curvature_norm : ‖d.target.curvature‖=‖physicalCurvature d hr‖ :=
  H1GaugeActionRegularity.norm_curvature_of_action hr d.physicalValues d.physicalGradient d.physical_weak
    d.gauge d.target.two d.action d.target.curvature (d.target.weak_curvature hr)

theorem curvature_ae : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i j : Fin 4,
    d.target.curvature x i j=MatrixFiber.transpose (d.gauge.value.val x)*
      physicalCurvature d hr x i j*d.gauge.value.val x := by
  rw [curvature_eq d hr]
  filter_upwards [TensorCurvatureTransfer.conjugate_ae d.gauge.value.val
    (physicalCurvature d hr) d.gauge.orthogonal] with x hx
  intro i j
  exact congrArg (fun F : HilbertCurvature.TensorFiber rank => F i j) hx

include hr in
theorem curvature_unique (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hF : WeakCurvature (ball (0 : Domain) r) d.target.two F) : F=d.target.curvature :=
  weakCurvature_unique d.target.two F d.target.curvature hF (d.target.weak_curvature hr)

end Data
end
end YangMillsUniqueness.Gauge.MetricGaugeNode
