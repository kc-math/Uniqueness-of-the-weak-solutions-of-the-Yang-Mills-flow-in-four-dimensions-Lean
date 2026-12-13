import YangMillsUniqueness.Gauge.NodeSourceGaugeUniqueness

/-! Inverse recovery for the SAME actual weak gauge: equal transformed
coefficients determine equal physical coefficients. The weak derivative
and proper orthogonality are derived from the actual nodes. -/
namespace YangMillsUniqueness.Gauge.NodePhysicalRecovery
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

variable {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (P Q : DiscreteRelativeGenerator.Node G b r)

/-- The inverse direction uses actual weak-gradient uniqueness, not
the forward transformed-connection uniqueness theorem. -/
theorem physical_eq_of_gauge_two_eq (hS : P.gauge.val=Q.gauge.val)
    (ha : P.connection.two=Q.connection.two) : P.physical=Q.physical := by
  have hd := NodeSourceGaugeUniqueness.derivative_eq P Q hS
  apply Lp.ext
  filter_upwards [P.derivative_ae,Q.derivative_ae,Q.gauge.property] with x hp hq hgroup
  rw [hS,ha,hd] at hp
  apply PiLp.ext
  intro i
  have hmul : P.physical x i*Q.gauge.val x=Q.physical x i*Q.gauge.val x :=
    sub_right_inj.mp ((hp i).symm.trans (hq i))
  have he := congrArg (fun z : MatrixFiber rank=>z*MatrixFiber.transpose (Q.gauge.val x)) hmul
  simpa only [mul_assoc,G.orthogonal _ hgroup,mul_one] using he

/-- In particular equality of the complete chosen connection
representatives recovers the physical class under the SAME gauge. -/
theorem physical_eq_of_gauge_connection_eq (hS : P.gauge.val=Q.gauge.val)
    (ha : P.connection=Q.connection) : P.physical=Q.physical :=
  physical_eq_of_gauge_two_eq P Q hS (congrArg SmallCoulombClosure.Representative.two ha)

end
end YangMillsUniqueness.Gauge.NodePhysicalRecovery
