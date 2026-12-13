import YangMillsUniqueness.Gauge.ClosedGroupWeakGauge
import YangMillsUniqueness.Spatial.WeakClosedGroupTangent

/-!
# Full weak normal Coulomb gauges for actual closed matrix groups

The constructed weak tangent theorem proves Lie-algebra membership of
the logarithmic derivative. Actual conjugation preserves the same Lie
algebra. For Lie-valued physical connections the transformed field is
therefore Lie-valued, so the variational projected Coulomb identity is
the full identity. No tangent-space premise is supplied.

The gauge lies in W1,2 and the transformed connection in L2. This does
not construct the critical H1/L4 small-curvature Uhlenbeck representative.
-/

namespace YangMillsUniqueness.Gauge.ClosedGroupCoulomb

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem transformed_mem_lie (G : ClosedMatrixGroup rank) (hr : 0 < r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hA : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, A x i ∈ G.lie)
    (S : VariationalGauge.Value c r G.carrier)
    (D a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S.val D)
    (hg : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, D x i = S.val x*a x i-A x i*S.val x) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, a x i ∈ G.lie := by
  have hlog := WeakClosedGroupTangent.logarithmicDerivative_mem_lie G hr S.val D hw S.property
  filter_upwards [hlog, hA, hg, S.property] with x hl hAx hge hs
  intro i
  have hr : MatrixFiber.transpose (S.val x)*S.val x = 1 := G.left_inverse hs
  have h := congrArg (fun Q => MatrixFiber.transpose (S.val x)*Q) (hge i)
  have he : MatrixFiber.transpose (S.val x)*D x i =
      a x i-MatrixFiber.transpose (S.val x)*A x i*S.val x := by
    simpa only [mul_sub, ← mul_assoc, hr, one_mul] using h
  have ha : a x i = MatrixFiber.transpose (S.val x)*D x i+
      MatrixFiber.transpose (S.val x)*A x i*S.val x := sub_eq_iff_eq_add.mp he.symm
  have hc : MatrixFiber.transpose (S.val x)*A x i*S.val x ∈ G.lie := by
    simpa only [ClosedMatrixGroup.conjugate, MatrixFiber.transpose_transpose] using
      G.conjugate_mem (G.transpose_mem hs) (hAx i)
  rw [ha]
  exact G.lie.add_mem (hl i) hc

/-- Every actual Lie-valued L2 physical connection on a Euclidean ball
has a group-valued W1,2 energy-minimizing gauge with a Lie-valued L2
transformed field satisfying all weak normal Coulomb tests. -/
theorem exists_weak_normal_coulomb (G : ClosedMatrixGroup rank) (hr : 0 < r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hA : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, A x i ∈ G.lie) :
    ∃ (S : VariationalGauge.Value c r G.carrier)
      (D a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
      WeakGradient (ball c r) S.val D ∧ ‖a‖ ≤ ‖A‖ ∧ ‖D‖ ≤ 2*‖A‖ ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i, D x i = S.val x*a x i-A x i*S.val x) ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i, a x i ∈ G.lie) ∧
      WeakNormalCoulomb (ball c r) a ∧
      ∀ (T : VariationalGauge.Value c r G.carrier)
        (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
        WeakGradient (ball c r) T.val E → ‖a‖ ≤ ‖VariationalGauge.transformed G.orthogonal A T E‖ := by
  obtain ⟨S, D, a, hw, hb, hd, hg, hstat, hmin⟩ := VariationalGauge.exists_stationary_transformed
    (fun _ hQ _ hR => G.mul_mem hQ hR) G.orthogonal hr G.isCompact_carrier G.one_mem A
  have ha := transformed_mem_lie G hr A hA S D a hw hg
  have hC := VariationalGauge.weakNormalCoulomb_of_stationary_of_mem hr G.lie (fun _ hV s => hV s) a ha hstat
  exact ⟨S, D, a, hw, hb, hd, hg, ha, hC, hmin⟩

end
end YangMillsUniqueness.Gauge.ClosedGroupCoulomb
