import YangMillsUniqueness.Gauge.VariationalCoulomb
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-!
# Variational weak gauges for actual closed orthogonal groups

Compactness, actual Lie algebra and every exponential variation direction
are constructed from the closed matrix group. The resulting connection's
Lie projection is weak normal Coulomb. Removing that projection for an
arbitrary subgroup still requires the corresponding weak tangent theorem;
that stronger conclusion is not an assumption or assertion here.
-/

namespace YangMillsUniqueness.Gauge.ClosedGroupWeakGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric
open WeakCoulombAlignment
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem exists_stationary_projected_coulomb (G : ClosedMatrixGroup rank) (hr : 0 < r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∃ (S : VariationalGauge.Value c r G.carrier)
      (D a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
      WeakGradient (ball c r) S.val D ∧ ‖a‖ ≤ ‖A‖ ∧ ‖D‖ ≤ 2*‖A‖ ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i, D x i = S.val x*a x i-A x i*S.val x) ∧
      VariationalGauge.ExponentialStationary (G := G.carrier) a ∧
      WeakNormalCoulomb (ball c r) (VariationalGauge.projectedConnection G.lie a) :=
  VariationalGauge.exists_stationary_projected_coulomb (fun _ hQ _ hR => G.mul_mem hQ hR)
    G.orthogonal hr G.isCompact_carrier G.one_mem G.lie (fun _ hV s => hV s) A

end
end YangMillsUniqueness.Gauge.ClosedGroupWeakGauge
