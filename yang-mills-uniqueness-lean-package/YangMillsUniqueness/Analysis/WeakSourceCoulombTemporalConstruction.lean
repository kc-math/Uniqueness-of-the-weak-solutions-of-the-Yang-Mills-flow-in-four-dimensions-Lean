import YangMillsUniqueness.Analysis.StaticIntervalCoulombTemporalConstruction
import YangMillsUniqueness.Analysis.RestrictedWeakTimePrimitive

/-!
# Temporal Coulomb construction from literal weak-time source data

The physical velocity is assumed L2 only on the actual time interval,
and its literal scalar-test weak derivative is the source assumption.
Its global extension and physical Bochner primitive are constructed.
The actual static and normalized discrete constructions then give the
same temporal Coulomb output and preserve the prescribed initial gauge.
The Euclidean spatial source conditions are explicit; no realization
of the geometric Struwe theorem or PDE uniqueness is asserted here.
-/

namespace YangMillsUniqueness.WeakSourceCoulombTemporalConstruction
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature DiscreteRelativeGenerator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (G : ClosedMatrixGroup rank) (c : Domain) {r T : ℝ}
variable (hr : 0<r) (hT : 0<T)
variable (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
variable (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
variable (q0 : Values (rank := rank) c r) (D0 : Gradients (rank := rank) c r)
variable (hw0 : ∀ i, WeakGradient (ball c r) (q0 i) (D0 i))
variable (hA0 : A ⟨0,le_rfl,hT.le⟩=WeakConnectionSobolev.valueTwo q0)
variable (hALie : ∀ t, ∀ᵐ x ∂(domainMeasure (ball c r)), ∀ i, A t x i∈G.lie)
variable (hweak : ∀ t, WeakExterior.WeakCurvature (ball c r) (A t) (F t))
variable (hpositive : ∀ t : Icc (0 : ℝ) T, 0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative (r := r) G c (A t))
variable (hsmall : ∀ t, ‖F t‖<Gauge.UniformSmoothCoulombBall.epsilon rank)
include hr q0 D0 hw0 hA0 hALie hweak hpositive hsmall

theorem nonempty_output_with_initial
    (P₀ : Node G c r)
    (hphysical : P₀.physical=A ⟨0,le_rfl,hT.le⟩)
    (hcurvature : P₀.connection.curvature=Gauge.TensorCurvatureTransfer.conjugate P₀.gauge.val
      (F ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property)
    (hPsmall : ‖P₀.connection.four‖≤Gauge.UniformSmoothCoulombBall.rho rank)
    (v : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (htime : Model.HasWeakTimeDerivative (ContinuousTimeLpTest.clamped hT.le A) v T) :
    Nonempty (ConstructedCoulombTemporal.Output G c r T (Gauge.UniformSmoothCoulombBall.rho rank)
      hT A F P₀.gauge.val (RestrictedWeakTimePrimitive.velocity hv)) := by
  have hp := WeakTimeDerivativePrimitive.primitive hT
    (ContinuousTimeLpTest.continuous_clamped hT.le A).continuousOn
    (RestrictedWeakTimePrimitive.velocity hv) (RestrictedWeakTimePrimitive.weak_derivative hv htime)
  have hW : ∀ t : Icc (0 : ℝ) T, A t-A ⟨0,le_rfl,hT.le⟩=
      ∫ s in 0..(t : ℝ), RestrictedWeakTimePrimitive.velocity hv s := by
    intro t
    have he := hp (t : ℝ) t.property
    simpa only [ContinuousTimeLpTest.clamped,projIcc_of_mem hT.le t.property,
      projIcc_of_mem hT.le (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩)] using he
  exact StaticIntervalCoulombTemporalConstruction.nonempty_output_with_initial G c hr hT A F
    q0 D0 hw0 hA0 hALie hweak hpositive hsmall P₀ hphysical hcurvature hPsmall _ hW

theorem exists_initial_output
    (v : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (htime : Model.HasWeakTimeDerivative (ContinuousTimeLpTest.clamped hT.le A) v T) :
    ∃ P₀ : Node G c r,
      P₀.physical=A ⟨0,le_rfl,hT.le⟩ ∧
      P₀.connection.curvature=Gauge.TensorCurvatureTransfer.conjugate P₀.gauge.val
        (F ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property ∧
      ‖P₀.connection.four‖≤Gauge.UniformSmoothCoulombBall.rho rank ∧
      Nonempty (ConstructedCoulombTemporal.Output G c r T (Gauge.UniformSmoothCoulombBall.rho rank)
        hT A F P₀.gauge.val (RestrictedWeakTimePrimitive.velocity hv)) := by
  have hp := WeakTimeDerivativePrimitive.primitive hT
    (ContinuousTimeLpTest.continuous_clamped hT.le A).continuousOn
    (RestrictedWeakTimePrimitive.velocity hv) (RestrictedWeakTimePrimitive.weak_derivative hv htime)
  have hW : ∀ t : Icc (0 : ℝ) T, A t-A ⟨0,le_rfl,hT.le⟩=
      ∫ s in 0..(t : ℝ), RestrictedWeakTimePrimitive.velocity hv s := by
    intro t
    have he := hp (t : ℝ) t.property
    simpa only [ContinuousTimeLpTest.clamped,projIcc_of_mem hT.le t.property,
      projIcc_of_mem hT.le (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩)] using he
  exact StaticIntervalCoulombTemporalConstruction.exists_initial_output G c hr hT A F
    q0 D0 hw0 hA0 hALie hweak hpositive hsmall _ hW

/-- Two physical paths with the same initial connection can use the same
constructed initial node and hence exactly the same initial gauge. Their
initial curvature equality is derived from genuine weak curvature. -/
theorem exists_common_initial_outputs
    (B : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
    (H : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
    (hinitial : B ⟨0,le_rfl,hT.le⟩=A ⟨0,le_rfl,hT.le⟩)
    (hBLie : ∀ t, ∀ᵐ x ∂(domainMeasure (ball c r)), ∀ i, B t x i∈G.lie)
    (hBweak : ∀ t, WeakExterior.WeakCurvature (ball c r) (B t) (H t))
    (hBpositive : ∀ t : Icc (0 : ℝ) T, 0<(t : ℝ) →
      StaticIntervalCoulombSources.HasSmoothGaugeRepresentative (r := r) G c (B t))
    (hBsmall : ∀ t, ‖H t‖<Gauge.UniformSmoothCoulombBall.epsilon rank)
    (v w : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (htime : Model.HasWeakTimeDerivative (ContinuousTimeLpTest.clamped hT.le A) v T)
    (hBtime : Model.HasWeakTimeDerivative (ContinuousTimeLpTest.clamped hT.le B) w T) :
    ∃ P₀ : Node G c r,
      Nonempty (ConstructedCoulombTemporal.Output G c r T (Gauge.UniformSmoothCoulombBall.rho rank)
        hT A F P₀.gauge.val (RestrictedWeakTimePrimitive.velocity hv)) ∧
      Nonempty (ConstructedCoulombTemporal.Output G c r T (Gauge.UniformSmoothCoulombBall.rho rank)
        hT B H P₀.gauge.val (RestrictedWeakTimePrimitive.velocity hw)) := by
  obtain ⟨P₀,hphysical,hcurvature,hPsmall,hout⟩ :=
    exists_initial_output G c hr hT A F q0 D0 hw0 hA0 hALie hweak hpositive hsmall v hv htime
  have hB0 : B ⟨0,le_rfl,hT.le⟩=WeakConnectionSobolev.valueTwo q0 := hinitial.trans hA0
  have hH0 : H ⟨0,le_rfl,hT.le⟩=F ⟨0,le_rfl,hT.le⟩ := by
    have hb := hBweak ⟨0,le_rfl,hT.le⟩
    rw [hinitial] at hb
    exact WeakExterior.weakCurvature_unique _ _ _ hb (hweak ⟨0,le_rfl,hT.le⟩)
  have hPc : P₀.connection.curvature=Gauge.TensorCurvatureTransfer.conjugate P₀.gauge.val
      (H ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property := by
    rw [hH0]
    exact hcurvature
  exact ⟨P₀,hout,nonempty_output_with_initial G c hr hT B H q0 D0 hw0 hB0
    hBLie hBweak hBpositive hBsmall P₀ (hphysical.trans hinitial.symm) hPc hPsmall w hw hBtime⟩

end
end YangMillsUniqueness.WeakSourceCoulombTemporalConstruction
