import YangMillsUniqueness.Spatial.SobolevTraceLinear

/-!
# Constants and mean subtraction in the genuine weak H1 graph

Every full Sobolev test decomposes into a mean-zero test and its actual
spatial mean. The derivative and the canonical sphere trace of this
decomposition are identified. This supplies the missing constant tests
when a Neumann equation is first solved on the mean-zero Hilbert space.
-/

namespace YangMillsUniqueness.Spatial.SobolevMeanDecomposition

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed SobolevTraceLinear WeakBallTrace BallPoincare
open Geometry.BallTraceEstimate
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

def constant (v : MatrixFiber rank) : Space rank c r :=
  ⟨WithLp.toLp 2 (Lp.const 2 (domainMeasure (ball c r)) v, 0),
    (mem_weakGraph_iff (ball c r) _).mpr (by
      apply SmoothWeakGradient.weakGradient_congr
        (SmoothWeakGradient.weakGradient_coordinateGradient
          (f := fun _ : Domain => v) contDiff_const (ball c r))
        (Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := domainMeasure (ball c r)) (c := v)).symm
      filter_upwards [Lp.coeFn_zero (E := CoefficientFiber rank) (p := (2 : ℝ≥0∞))
        (μ := domainMeasure (ball c r))] with x hx
      change coordinateGradient (fun _ : Domain => v) x = (0 : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) x
      rw [hx]
      ext i
      simp [SmoothWeakGradient.coordinateGradient_apply])⟩

@[simp] theorem graphValue_constant (v : MatrixFiber rank) :
    graphValue (constant (c := c) (r := r) v) = Lp.const 2 (domainMeasure (ball c r)) v := rfl

@[simp] theorem graphGradient_constant (v : MatrixFiber rank) :
    graphGradient (constant (c := c) (r := r) v) = 0 := rfl

theorem traceL_constant (hr : 0 < r) (v : MatrixFiber rank) :
    traceL hr (constant (c := c) v) = Lp.const 2 sphereMeasure v := by
  rw [traceL_apply]
  simp only [graphValue_constant, graphGradient_constant]
  rw [trace_eq_smoothTrace c hr _ _ _ (fun _ : Domain => v) contDiff_const
    (Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := domainMeasure (ball c r)) (c := v))]
  · apply Lp.ext
    filter_upwards [smoothTrace_coe_ae c r (fun _ : Domain => v) contDiff_const,
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := sphereMeasure) (c := v)] with θ ht hv
    rw [ht, hv]
    rfl
  · filter_upwards [Lp.coeFn_zero (E := CoefficientFiber rank) (p := (2 : ℝ≥0∞))
      (μ := domainMeasure (ball c r))] with x hx
    rw [hx]
    ext i
    simp [SmoothWeakGradient.coordinateGradient_apply]

def centeredValue (z : Space rank c r) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  graphValue z - Lp.const 2 (domainMeasure (ball c r)) (spatialMean (ball c r) (graphValue z))

theorem centeredValue_ae (z : Space rank c r) : centeredValue z =ᵐ[domainMeasure (ball c r)]
    fun x => graphValue z x - spatialMean (ball c r) (graphValue z) := by
  filter_upwards [Lp.coeFn_sub (graphValue z)
    (Lp.const 2 (domainMeasure (ball c r)) (spatialMean (ball c r) (graphValue z))),
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := domainMeasure (ball c r))
      (c := spatialMean (ball c r) (graphValue z))] with x hs hc
  change (graphValue z-Lp.const 2 (domainMeasure (ball c r)) (spatialMean (ball c r) (graphValue z)) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) x = _
  rw [hs]
  change graphValue z x - (Lp.const 2 (domainMeasure (ball c r)) (spatialMean (ball c r) (graphValue z))) x = _
  rw [hc]
  rfl

def center (z : Space rank c r) : MeanZeroSpace (rank := rank) (ball c r) :=
  ofWeakGradient (ball c r) (centeredValue z) (graphGradient z)
    (SmoothWeakGradient.weakGradient_congr
      (CriticalPoincareBridge.weakGradient_sub_const (weak_gradient z)
        (spatialMean (ball c r) (graphValue z)))
      (centeredValue_ae z).symm (EventuallyEq.refl _ _))
    ((integral_congr_ae (centeredValue_ae z)).trans
      (CriticalPoincareBridge.integral_sub_spatialMean (ball c r) (graphValue z)))

@[simp] theorem value_center (z : Space rank c r) : value (ball c r) (center z) = centeredValue z := rfl
@[simp] theorem gradient_center (z : Space rank c r) :
    gradient (ball c r) (center z) = graphGradient z := rfl

theorem meanInclusion_center (z : Space rank c r) :
    meanInclusion (center z) = z-constant (spatialMean (ball c r) (graphValue z)) := by
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · rfl
  · change graphGradient z = graphGradient z - 0
    rw [sub_zero]

theorem trace_center (hr : 0 < r) (z : Space rank c r) :
    meanTraceL hr (center z) = traceL hr z -
      Lp.const 2 sphereMeasure (spatialMean (ball c r) (graphValue z)) := by
  change traceL hr (meanInclusion (center z)) = _
  rw [meanInclusion_center, map_sub, traceL_constant]

end
end YangMillsUniqueness.Spatial.SobolevMeanDecomposition
