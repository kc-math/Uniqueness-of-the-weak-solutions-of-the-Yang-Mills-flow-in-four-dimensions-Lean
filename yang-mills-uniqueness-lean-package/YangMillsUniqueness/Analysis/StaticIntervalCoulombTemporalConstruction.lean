import YangMillsUniqueness.Analysis.StaticIntervalCoulombSources
import YangMillsUniqueness.Analysis.NormalizedCoulombDataConstruction

/-!
# Actual normalized temporal Coulomb output from interval source data

The proved uniform static gauge theorem supplies the actual nodes at
every interval point. Explicit partitions and constructed minimizing
rotations supply the normalized discrete data. The temporal compactness
and identification theorem then constructs the actual output path and
its generator. The chosen initial node remains an explicit input so
different physical paths may use precisely the same initial gauge.

Physical Lie membership, the actual weak curvature, positive-time weak
proper-group gauges to smooth Lie representatives, and the physical
Bochner primitive are source hypotheses. No static node family,
minimizers, increment estimate or limiting gauge path is assumed.
-/

namespace YangMillsUniqueness.StaticIntervalCoulombTemporalConstruction
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature DiscreteRelativeGenerator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (G : ClosedMatrixGroup rank) (c : Domain) {r T : ℝ}

private theorem output_of_admits (hr : 0 < r) (hT : 0 < T) {ρ : ℝ}
    (hρ : 8*CoulombBallSobolev.criticalConstant*ρ ≤ 1)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
    (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
    (hALie : ∀ t, ∀ᵐ x ∂(domainMeasure (ball c r)), ∀ i, A t x i ∈ G.lie)
    (hs : ∀ t, SmallGaugeBranch.Admits G c r ρ (A t) (F t))
    (P₀ : Node G c r)
    (hphysical : P₀.physical = A ⟨0,le_rfl,hT.le⟩)
    (hcurvature : P₀.connection.curvature = Gauge.TensorCurvatureTransfer.conjugate P₀.gauge.val
      (F ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property)
    (hPsmall : ‖P₀.connection.four‖ ≤ ρ)
    (W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ))
    (hW : ∀ t : Icc (0 : ℝ) T, A t - A ⟨0,le_rfl,hT.le⟩ = ∫ u in 0..(t : ℝ), W u) :
    Nonempty (ConstructedCoulombTemporal.Output G c r T ρ hT A F P₀.gauge.val W) := by
  let B := NormalizedCoulombConstruction.Data.ofAdmits (G := G) (c := c) (r := r) (T := T)
    (ρ := ρ) hr hT A F hs P₀ hphysical hcurvature hPsmall
  have hout := NormalizedCoulombConstruction.nonempty_output (G := G) (c := c) (r := r) (T := T)
    (ρ := ρ) hr hT hρ A F hALie P₀.gauge.val W hW B
  exact hout

private theorem initial_mem_lie (hT : 0 < T)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
    (q0 : Values (rank := rank) c r)
    (hA0 : A ⟨0,le_rfl,hT.le⟩ = WeakConnectionSobolev.valueTwo q0)
    (hALie : ∀ t, ∀ᵐ x ∂(domainMeasure (ball c r)), ∀ i, A t x i ∈ G.lie) :
    ∀ᵐ x ∂(domainMeasure (ball c r)), ∀ i, q0 i x ∈ G.lie := by
  have hl := hALie ⟨0,le_rfl,hT.le⟩
  rw [hA0] at hl
  filter_upwards [hl,WeakConnectionSobolev.valueTwo_ae q0] with x hx hq
  intro i
  have hi : WeakConnectionSobolev.valueTwo q0 x i = q0 i x :=
    congrArg (fun D : CoefficientFiber rank => D i) hq
  exact hi ▸ hx i

variable (hr : 0 < r) (hT : 0 < T)
variable (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
variable (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
variable (q0 : Values (rank := rank) c r) (D0 : Gradients (rank := rank) c r)
variable (hw0 : ∀ i, WeakGradient (ball c r) (q0 i) (D0 i))
variable (hA0 : A ⟨0,le_rfl,hT.le⟩ = WeakConnectionSobolev.valueTwo q0)
variable (hALie : ∀ t, ∀ᵐ x ∂(domainMeasure (ball c r)), ∀ i, A t x i ∈ G.lie)
variable (hweak : ∀ t, WeakExterior.WeakCurvature (ball c r) (A t) (F t))
variable (hpositive : ∀ t : Icc (0 : ℝ) T, 0 < (t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative (r := r) G c (A t))
variable (hsmall : ∀ t, ‖F t‖ < Gauge.UniformSmoothCoulombBall.epsilon rank)
include hr q0 D0 hw0 hA0 hALie hweak hpositive hsmall

/-- An actual normalized temporal output with the prescribed initial
node's gauge, using only the displayed source conditions. -/
theorem nonempty_output_with_initial
    (P₀ : Node G c r)
    (hphysical : P₀.physical = A ⟨0,le_rfl,hT.le⟩)
    (hcurvature : P₀.connection.curvature = Gauge.TensorCurvatureTransfer.conjugate P₀.gauge.val
      (F ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property)
    (hPsmall : ‖P₀.connection.four‖ ≤ Gauge.UniformSmoothCoulombBall.rho rank)
    (W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ))
    (hW : ∀ t : Icc (0 : ℝ) T, A t - A ⟨0,le_rfl,hT.le⟩ = ∫ u in 0..(t : ℝ), W u) :
    Nonempty (ConstructedCoulombTemporal.Output G c r T (Gauge.UniformSmoothCoulombBall.rho rank)
      hT A F P₀.gauge.val W) := by
  have hLie0 := initial_mem_lie (r := r) G c hT A q0 hA0 hALie
  have hs := StaticIntervalCoulombSources.admits_all G c hr hT A F q0 D0 hw0 hA0
    hLie0 hweak hpositive hsmall
  have hAbs := Gauge.UniformSmoothCoulombBall.absorption rank
  generalize hρeq : Gauge.UniformSmoothCoulombBall.rho rank = ρ at hPsmall ⊢
  have hsρ : ∀ t, SmallGaugeBranch.Admits G c r ρ (A t) (F t) := hρeq ▸ hs
  have hAbsρ : 8*CoulombBallSobolev.criticalConstant*ρ ≤ 1 := hρeq ▸ hAbs
  have hout := output_of_admits (ρ := ρ) G c hr hT hAbsρ A F hALie hsρ P₀ hphysical hcurvature hPsmall W hW
  exact hout

/-- The initial node can also be constructed from the same actual static
source conditions; its selected gauge then initializes the output. -/
theorem exists_initial_output
    (W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ))
    (hW : ∀ t : Icc (0 : ℝ) T, A t - A ⟨0,le_rfl,hT.le⟩ = ∫ u in 0..(t : ℝ), W u) :
    ∃ P₀ : Node G c r,
      P₀.physical = A ⟨0,le_rfl,hT.le⟩ ∧
      P₀.connection.curvature = Gauge.TensorCurvatureTransfer.conjugate P₀.gauge.val
        (F ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property ∧
      ‖P₀.connection.four‖ ≤ Gauge.UniformSmoothCoulombBall.rho rank ∧
      Nonempty (ConstructedCoulombTemporal.Output G c r T (Gauge.UniformSmoothCoulombBall.rho rank)
        hT A F P₀.gauge.val W) := by
  have hLie0 := initial_mem_lie (r := r) G c hT A q0 hA0 hALie
  have hs := StaticIntervalCoulombSources.admits_all G c hr hT A F q0 D0 hw0 hA0
    hLie0 hweak hpositive hsmall
  obtain ⟨P₀,hphysical,hPsmall,hcurvature⟩ := hs ⟨0,le_rfl,hT.le⟩
  exact ⟨P₀,hphysical,hcurvature,hPsmall,
    nonempty_output_with_initial G c hr hT A F q0 D0 hw0 hA0 hALie hweak hpositive hsmall
      P₀ hphysical hcurvature hPsmall W hW⟩

end
end YangMillsUniqueness.StaticIntervalCoulombTemporalConstruction
