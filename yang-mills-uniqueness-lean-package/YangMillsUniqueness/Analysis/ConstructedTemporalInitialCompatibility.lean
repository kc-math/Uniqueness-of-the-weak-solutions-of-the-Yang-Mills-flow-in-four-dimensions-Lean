import YangMillsUniqueness.Analysis.ConstructedCoulombTemporal
import YangMillsUniqueness.Gauge.NodeSourceGaugeUniqueness

/-! Constructed temporal outputs with the same initial gauge and
physical initial value have identical initial H1/L4 target classes.
The comparison's initial trace is a conclusion of the actual node
equations and weak derivative uniqueness. -/

namespace YangMillsUniqueness.ConstructedTemporalInitialCompatibility
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r T ρ σ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
  {W V : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G c r T ρ hT A F S₀ W)
  (Z : ConstructedCoulombTemporal.Output G c r T σ hT B H S₀ V)

theorem gauge_eq : (U.node ⟨0,le_rfl,hT.le⟩).gauge.val=(Z.node ⟨0,le_rfl,hT.le⟩).gauge.val := U.initial.trans Z.initial.symm

theorem two_eq (h0 : A ⟨0,le_rfl,hT.le⟩=B ⟨0,le_rfl,hT.le⟩) : (U.node ⟨0,le_rfl,hT.le⟩).connection.two=(Z.node ⟨0,le_rfl,hT.le⟩).connection.two :=
  Gauge.NodeSourceGaugeUniqueness.two_eq _ _ ((U.physical ⟨0,le_rfl,hT.le⟩).trans (h0.trans (Z.physical ⟨0,le_rfl,hT.le⟩).symm)) (gauge_eq U Z)

theorem four_eq (h0 : A ⟨0,le_rfl,hT.le⟩=B ⟨0,le_rfl,hT.le⟩) : (U.node ⟨0,le_rfl,hT.le⟩).connection.four=(Z.node ⟨0,le_rfl,hT.le⟩).connection.four :=
  Gauge.NodeSourceGaugeUniqueness.four_eq _ _ ((U.physical ⟨0,le_rfl,hT.le⟩).trans (h0.trans (Z.physical ⟨0,le_rfl,hT.le⟩).symm)) (gauge_eq U Z)

theorem tensor_eq (h0 : A ⟨0,le_rfl,hT.le⟩=B ⟨0,le_rfl,hT.le⟩) : (U.node ⟨0,le_rfl,hT.le⟩).connection.tensor=(Z.node ⟨0,le_rfl,hT.le⟩).connection.tensor :=
  Gauge.NodeSourceGaugeUniqueness.tensor_eq _ _ ((U.physical ⟨0,le_rfl,hT.le⟩).trans (h0.trans (Z.physical ⟨0,le_rfl,hT.le⟩).symm)) (gauge_eq U Z)

end
end YangMillsUniqueness.ConstructedTemporalInitialCompatibility
