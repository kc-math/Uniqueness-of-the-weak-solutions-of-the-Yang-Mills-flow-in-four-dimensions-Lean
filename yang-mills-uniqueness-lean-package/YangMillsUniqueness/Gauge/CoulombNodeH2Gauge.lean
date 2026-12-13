import YangMillsUniqueness.Gauge.H1GaugeRegularity
import YangMillsUniqueness.Analysis.DiscreteRelativeGenerator

/-!
# The same constructed Coulomb-node gauge has actual H2 derivatives

When a node's physical connection has genuine H1 coefficients, its literal
first-order equation and actual H1 target supply L4 first derivatives and
L2 second weak derivatives of the same gauge. No new gauge is selected.
-/

namespace YangMillsUniqueness.Gauge.CoulombNodeH2Gauge
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}

theorem exists_secondWeakGradient (hr : 0 < r) (P : DiscreteRelativeGenerator.Node G c r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hphysical : P.physical=WeakConnectionSobolev.valueTwo q) :
    ∃ (E4 : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
      (H : Gradients (rank := rank) c r),
      E4 =ᵐ[domainMeasure (ball c r)] P.derivative ∧
      (∀ i, WeakGradient (ball c r) (fun x => P.derivative x i) (H i)) ∧
      ‖E4‖≤‖P.connection.four‖+‖WeakConnectionSobolev.valueFour c hr q D hw‖ := by
  have he : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      P.derivative x i=P.gauge.val x*P.connection.values i x-q i x*P.gauge.val x := by
    filter_upwards [P.derivative_ae,P.connection.two_ae,WeakConnectionSobolev.valueTwo_ae q] with x hd ht hq
    intro i
    rw [hd i,ht,hphysical,hq]
    rfl
  obtain ⟨E4,H,hE,hbound,hweak,_hformula,_hsecondBound⟩ :=
    H1GaugeRegularity.exists_secondWeakGradient hr q P.connection.values D P.connection.gradient
      hw P.connection.weak_gradient P.gauge.val P.derivative P.weak_gradient P.orthogonal.property he
  have hfour : WeakConnectionSobolev.valueFour c hr P.connection.values P.connection.gradient
      P.connection.weak_gradient=P.connection.four :=
    Lp.ext ((WeakConnectionSobolev.valueFour_ae c hr P.connection.values P.connection.gradient
      P.connection.weak_gradient).trans P.connection.four_ae.symm)
  rw [hfour] at hbound
  exact ⟨E4,H,hE,hweak,hbound⟩

end
end YangMillsUniqueness.Gauge.CoulombNodeH2Gauge
