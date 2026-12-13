import YangMillsUniqueness.Gauge.GaugeNodeAssembly
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-! Equal physical sources and the same actual weak gauge determine
the same transformed node values. Weak derivative uniqueness also
identifies the target's full derivative tensor and critical L4 class.
No irreducibility or uniqueness of Coulomb gauge fixing is assumed. -/

namespace YangMillsUniqueness.Gauge.NodeSourceGaugeUniqueness
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (P Q : DiscreteRelativeGenerator.Node G c r)

theorem derivative_eq (hS : P.gauge.val=Q.gauge.val) : P.derivative=Q.derivative := by
  apply LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball P.gauge.val _ _ P.weak_gradient
  rw [hS]
  exact Q.weak_gradient

theorem two_eq (hA : P.physical=Q.physical) (hS : P.gauge.val=Q.gauge.val) :
    P.connection.two=Q.connection.two := by
  have hd := derivative_eq P Q hS
  rw [←GaugeNodeAssembly.ofNode_gauged P,←GaugeNodeAssembly.ofNode_gauged Q]
  apply Lp.ext
  filter_upwards [(GaugeNodeAssembly.ofNode P).gauged_ae P.physical,
    (GaugeNodeAssembly.ofNode Q).gauged_ae Q.physical] with x hp hq
  apply PiLp.ext
  intro j
  rw [hp j,hq j]
  change MatrixFiber.transpose (P.gauge.val x)*P.derivative x j+
    MatrixFiber.transpose (P.gauge.val x)*P.physical x j*P.gauge.val x=
    MatrixFiber.transpose (Q.gauge.val x)*Q.derivative x j+
      MatrixFiber.transpose (Q.gauge.val x)*Q.physical x j*Q.gauge.val x
  rw [hS,hd,hA]

theorem four_eq (hA : P.physical=Q.physical) (hS : P.gauge.val=Q.gauge.val) :
    P.connection.four=Q.connection.four := by
  apply Lp.ext
  filter_upwards [Lp.ext_iff.mp (two_eq P Q hA hS),P.connection.four_ae,P.connection.two_ae,
    Q.connection.four_ae,Q.connection.two_ae] with x ht hpf hpt hqf hqt
  exact hpf.trans (hpt.symm.trans (ht.trans (hqt.trans hqf.symm)))

theorem values_eq (hA : P.physical=Q.physical) (hS : P.gauge.val=Q.gauge.val) (j : Fin 4) :
    P.connection.values j=Q.connection.values j := by
  have h := congrArg (WeakSobolevClosed.coefficientProjection (ball c r) j) (two_eq P Q hA hS)
  simpa only [SmallCoulombClosure.Representative.two,CoulombBallSobolev.valueTwo,
    WeakSobolevClosed.coefficientProjection,HilbertArrayLp.project_assemble] using h

theorem tensor_eq (hA : P.physical=Q.physical) (hS : P.gauge.val=Q.gauge.val) :
    P.connection.tensor=Q.connection.tensor := by
  have hd (j : Fin 4) : P.connection.gradient j=Q.connection.gradient j := by
    apply LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball (P.connection.values j) _ _
      (P.connection.weak_gradient j)
    rw [values_eq P Q hA hS j]
    exact Q.connection.weak_gradient j
  change gradientTensor P.connection.gradient=gradientTensor Q.connection.gradient
  rw [funext hd]

end
end YangMillsUniqueness.Gauge.NodeSourceGaugeUniqueness
