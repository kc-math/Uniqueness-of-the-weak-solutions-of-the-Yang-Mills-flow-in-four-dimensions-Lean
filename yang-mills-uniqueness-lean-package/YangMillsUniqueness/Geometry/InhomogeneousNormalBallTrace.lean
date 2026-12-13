import YangMillsUniqueness.Geometry.WeakNormalBallTrace
import YangMillsUniqueness.Spatial.SobolevTraceLinear

/-!
# Zero canonical normal trace with a nonzero weak divergence

The full Green-compatible potential identity characterizes zero canonical
normal trace for any genuine H1 one-form. The divergence need not vanish.
The converse uses the proved smooth trace approximation of this same
normal trace, rather than a surjectivity assumption on a trace operator.
-/

namespace YangMillsUniqueness.Geometry.InhomogeneousNormalBallTrace
noncomputable section
open MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment BallPoincare BallTraceEstimate WeakBallTrace
open WeakNormalBallTrace SobolevTraceLinear
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

private theorem continuous_memLp_ball {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) {f : Domain → V} (hf : Continuous f) :
    MemLp f 2 (domainMeasure (ball c r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) 2).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

theorem normalTrace_eq_zero_iff (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    normalTrace c hr q D hq = 0 ↔
      ∀ (v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
        (G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
        WeakGradient (ball c r) v G → gradientPairing q G + inner ℝ (weakDivergence D) v = 0 := by
  constructor
  · intro hν v G hv
    have he := green c hr q D hq v G hv
    simpa only [hν,inner_zero_left,mul_zero] using he
  · intro htest
    obtain ⟨f,hf,hlim⟩ := exists_smooth_normalTrace_approximation c hr q D hq
    have hz (n : ℕ) : inner ℝ (normalTrace c hr q D hq) (smoothTrace c r (f n) (hf n)) = 0 := by
      have hvLp := continuous_memLp_ball c r (hf n).continuous
      have hGLp := continuous_memLp_ball c r (continuous_coordinateGradient (hf n))
      let v := hvLp.toLp (f n)
      let G := hGLp.toLp (coordinateGradient (f n))
      have hw : WeakGradient (ball c r) v G :=
        SmoothWeakGradient.weakGradient_congr (SmoothWeakGradient.weakGradient_coordinateGradient (hf n) _)
          hvLp.coeFn_toLp.symm hGLp.coeFn_toLp.symm
      have he := green c hr q D hq v G hw
      rw [htest v G hw,
        trace_eq_smoothTrace c hr v G hw (f n) (hf n) hvLp.coeFn_toLp hGLp.coeFn_toLp] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 3 hr.ne')
    have ht : Tendsto (fun n => inner ℝ (normalTrace c hr q D hq) (smoothTrace c r (f n) (hf n)))
        atTop (𝓝 (inner ℝ (normalTrace c hr q D hq) (normalTrace c hr q D hq))) :=
      tendsto_const_nhds.inner hlim
    have hself : inner ℝ (normalTrace c hr q D hq) (normalTrace c hr q D hq) = 0 :=
      tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz n).symm))
    exact inner_self_eq_zero.mp hself

theorem normalTrace_eq_zero_iff_graph_tests (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    normalTrace c hr q D hq = 0 ↔ ∀ w : Space rank c r,
      gradientPairing q (graphGradient w) + inner ℝ (weakDivergence D) (graphValue w) = 0 := by
  rw [normalTrace_eq_zero_iff c hr q D hq]
  constructor
  · intro htest w
    exact htest (graphValue w) (graphGradient w) (weak_gradient w)
  · intro htest v G hv
    let w : Space rank c r := ⟨WithLp.toLp 2 (v,G), (WeakSobolevClosed.mem_weakGraph_iff (ball c r) _).mpr hv⟩
    exact htest w

theorem normalTrace_eq_zero_of_divergence_pairing (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) (hdiv : weakDivergence D = f)
    (htest : ∀ w : Space rank c r, gradientPairing q (graphGradient w) = -inner ℝ f (graphValue w)) :
    normalTrace c hr q D hq = 0 := by
  apply (normalTrace_eq_zero_iff_graph_tests c hr q D hq).mpr
  intro w
  rw [htest w,hdiv,neg_add_cancel]

end
end YangMillsUniqueness.Geometry.InhomogeneousNormalBallTrace
