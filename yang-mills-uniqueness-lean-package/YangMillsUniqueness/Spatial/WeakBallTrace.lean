import YangMillsUniqueness.Spatial.WeakBallSmoothDensity
import YangMillsUniqueness.Geometry.BallTraceEstimate

/-!
# The actual L2 sphere trace of weak Sobolev fields

Full-ball smooth approximation and the proved smooth sphere estimate
construct a boundary L2 class. The class is independent of every choice
of approximating sequence. The trace here is parametrized on the unit
sphere; physical surface integrals carry the radius-cubed factor.
-/

namespace YangMillsUniqueness.Spatial.WeakBallTrace

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Elementary extension lemma for a map controlled by the sum of two
metric distances. It will be applied to the actual smooth trace estimate. -/
private theorem cauchySeq_of_two_bounds {E F G : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {u : ℕ → E} {v : ℕ → F} {w : ℕ → G}
    (hu : CauchySeq u) (hv : CauchySeq v) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n m, dist (w n) (w m) ≤ K * (dist (u n) (u m) + dist (v n) (v m))) :
    CauchySeq w := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := ε / (4 * (K + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Nu, hNu⟩ := Metric.cauchySeq_iff.mp hu δ hδ
  obtain ⟨Nv, hNv⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  refine ⟨max Nu Nv, ?_⟩
  intro n hn m hm
  have hu' := hNu n (le_trans (le_max_left _ _) hn) m (le_trans (le_max_left _ _) hm)
  have hv' := hNv n (le_trans (le_max_right _ _) hn) m (le_trans (le_max_right _ _) hm)
  have hδeq : (4 * (K+1)) * δ = ε := by
    dsimp only [δ]
    field_simp
  have hkδ : K * (dist (u n) (u m) + dist (v n) (v m)) ≤ K * (2*δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have hε' : K * (2*δ) < ε := by nlinarith
  exact (hb n m).trans_lt (hkδ.trans_lt hε')

private theorem tendsto_dist_zero_of_two_bounds {E F G : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {u u' : ℕ → E} {v v' : ℕ → F} {w w' : ℕ → G}
    {q : E} {D : F} (hu : Tendsto u atTop (𝓝 q)) (hu' : Tendsto u' atTop (𝓝 q))
    (hv : Tendsto v atTop (𝓝 D)) (hv' : Tendsto v' atTop (𝓝 D)) {K : ℝ}
    (hb : ∀ n, dist (w n) (w' n) ≤ K * (dist (u n) (u' n) + dist (v n) (v' n))) :
    Tendsto (fun n => dist (w n) (w' n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => dist_nonneg) hb
  simpa only [dist_self, zero_add, mul_zero] using
    tendsto_const_nhds.mul ((hu.dist hu').add (hv.dist hv'))

variable {rank : ℕ}

/-- A sequence of genuine global smooth fields approximating both
components of the weak Sobolev pair on the full ball. -/
structure SmoothApproximation (c : Domain) (r : ℝ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) where
  field : ℕ → Domain → MatrixFiber rank
  value : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))
  gradient : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))
  smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (field n)
  value_ae : ∀ n, value n =ᵐ[domainMeasure (ball c r)] field n
  gradient_ae : ∀ n, gradient n =ᵐ[domainMeasure (ball c r)] coordinateGradient (field n)
  value_tendsto : Tendsto value atTop (𝓝 q)
  gradient_tendsto : Tendsto gradient atTop (𝓝 D)

theorem nonempty_smoothApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D) : Nonempty (SmoothApproximation c r q D) := by
  obtain ⟨f, v, G, hf, hv, hG, hlim, hDlim⟩ :=
    WeakBallSmoothDensity.exists_smooth_approximation_ball c hr q D hweak
  exact ⟨⟨f, v, G, hf, hv, hG, hlim, hDlim⟩⟩


open Geometry.BallTraceEstimate

/-- Boundary L2 uses the genuine sphere measure on unit directions. -/
abbrev BoundaryL2 (rank : ℕ) := Lp (MatrixFiber rank) 2 sphereMeasure

/-- The quantitative smooth estimate applied to differences. -/
theorem smoothTrace_dist_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (f g : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (q q' : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D D' : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : q =ᵐ[domainMeasure (ball c r)] f) (hq' : q' =ᵐ[domainMeasure (ball c r)] g)
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient f)
    (hD' : D' =ᵐ[domainMeasure (ball c r)] coordinateGradient g) :
    dist (smoothTrace c r f hf) (smoothTrace c r g hg) ≤
      traceConstant r * (dist q q' + dist D D') := by
  have hv : q-q' =ᵐ[domainMeasure (ball c r)] f-g :=
    (Lp.coeFn_sub q q').trans (hq.sub hq')
  have hG : D-D' =ᵐ[domainMeasure (ball c r)] coordinateGradient (f-g) := by
    filter_upwards [Lp.coeFn_sub D D', hD, hD'] with x hx hy hz
    simp only [hx, Pi.sub_apply, hy, hz, coordinateGradient_sub f g hf hg]
  have h := smoothTrace_norm_le c hr (f-g) (hf.sub hg) (q-q') (D-D') hv hG
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← smoothTrace_sub c r f g hf hg]
  exact h

namespace SmoothApproximation

variable {c : Domain} {r : ℝ}
    {q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}

/-- Actual sphere restrictions of each approximating smooth field. -/
def boundary (A : SmoothApproximation c r q D) (n : ℕ) : BoundaryL2 rank :=
  smoothTrace c r (A.field n) ((A.smooth n).of_le (by simp))

theorem boundary_dist_le (hr : 0 < r) (A B : SmoothApproximation c r q D) (n m : ℕ) :
    dist (A.boundary n) (B.boundary m) ≤ traceConstant r *
      (dist (A.value n) (B.value m) + dist (A.gradient n) (B.gradient m)) :=
  smoothTrace_dist_le c hr (A.field n) (B.field m)
    ((A.smooth n).of_le (by simp)) ((B.smooth m).of_le (by simp))
    (A.value n) (B.value m) (A.gradient n) (B.gradient m)
    (A.value_ae n) (B.value_ae m) (A.gradient_ae n) (B.gradient_ae m)

theorem boundary_cauchy (hr : 0 < r) (A : SmoothApproximation c r q D) :
    CauchySeq A.boundary :=
  cauchySeq_of_two_bounds A.value_tendsto.cauchySeq A.gradient_tendsto.cauchySeq
    (Real.sqrt_nonneg _) (boundary_dist_le hr A A)

theorem boundary_dist_tendsto_zero (hr : 0 < r) (A B : SmoothApproximation c r q D) :
    Tendsto (fun n => dist (A.boundary n) (B.boundary n)) atTop (𝓝 0) :=
  tendsto_dist_zero_of_two_bounds A.value_tendsto B.value_tendsto
    A.gradient_tendsto B.gradient_tendsto (fun n => boundary_dist_le hr A B n n)

end SmoothApproximation

/-- A boundary class is the trace precisely when every actual smooth
full-ball graph approximation converges to it. -/
def IsTrace (c : Domain) (r : ℝ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (τ : BoundaryL2 rank) : Prop :=
  ∀ A : SmoothApproximation c r q D, Tendsto A.boundary atTop (𝓝 τ)

/-- The smooth sphere restrictions converge, and their limit is independent
of all choices of the actual strong Sobolev approximation. -/
theorem exists_isTrace (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D) : ∃ τ, IsTrace c r q D τ := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hweak
  obtain ⟨τ, hτ⟩ := cauchySeq_tendsto_of_complete (A.boundary_cauchy hr)
  refine ⟨τ, fun B => ?_⟩
  exact hτ.congr_dist (A.boundary_dist_tendsto_zero hr B)

theorem IsTrace.unique {c : Domain} {r : ℝ} (hr : 0 < r)
    {q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    (hweak : WeakGradient (ball c r) q D) {τ τ' : BoundaryL2 rank}
    (hτ : IsTrace c r q D τ) (hτ' : IsTrace c r q D τ') : τ = τ' := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hweak
  exact tendsto_nhds_unique (hτ A) (hτ' A)

/-- The actual L2 trace of a weak Sobolev pair on a positive-radius ball. -/
def trace (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D) : BoundaryL2 rank :=
  (exists_isTrace c hr q D hweak).choose

theorem trace_isTrace (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D) :
    IsTrace c r q D (trace c hr q D hweak) :=
  (exists_isTrace c hr q D hweak).choose_spec

/-- The quantitative squared trace bound survives passage to actual weak
Sobolev fields. Multiply both sides by `r³` for physical surface measure. -/
theorem trace_norm_sq_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D) :
    ‖trace c hr q D hweak‖ ^ 2 ≤ (5 / r ^ 4) * ‖q‖ ^ 2 + (1 / r ^ 2) * ‖D‖ ^ 2 := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hweak
  apply le_of_tendsto_of_tendsto ((trace_isTrace c hr q D hweak A).norm.pow 2)
    (((A.value_tendsto.norm.pow 2).const_mul (5 / r ^ 4)).add
      ((A.gradient_tendsto.norm.pow 2).const_mul (1 / r ^ 2)))
  exact Eventually.of_forall fun n => smoothTrace_norm_sq_le c hr (A.field n)
    ((A.smooth n).of_le (by simp)) (A.value n) (A.gradient n) (A.value_ae n) (A.gradient_ae n)

theorem trace_norm_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D) :
    ‖trace c hr q D hweak‖ ≤ traceConstant r * (‖q‖ + ‖D‖) := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hweak
  apply le_of_tendsto_of_tendsto (trace_isTrace c hr q D hweak A).norm
    ((A.value_tendsto.norm.add A.gradient_tendsto.norm).const_mul (traceConstant r))
  exact Eventually.of_forall fun n => smoothTrace_norm_le c hr (A.field n)
    ((A.smooth n).of_le (by simp)) (A.value n) (A.gradient n) (A.value_ae n) (A.gradient_ae n)


/-- The trace is Lipschitz in the two actual L2 components of the weak
Sobolev graph. In particular, strong graph convergence implies strong
boundary convergence. -/
theorem trace_dist_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q q' : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D D' : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D) (hweak' : WeakGradient (ball c r) q' D') :
    dist (trace c hr q D hweak) (trace c hr q' D' hweak') ≤
      traceConstant r * (dist q q' + dist D D') := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hweak
  obtain ⟨B⟩ := nonempty_smoothApproximation c hr q' D' hweak'
  apply le_of_tendsto_of_tendsto
    ((trace_isTrace c hr q D hweak A).dist (trace_isTrace c hr q' D' hweak' B))
    (((A.value_tendsto.dist B.value_tendsto).add
      (A.gradient_tendsto.dist B.gradient_tendsto)).const_mul (traceConstant r))
  exact Eventually.of_forall fun n => smoothTrace_dist_le c hr (A.field n) (B.field n)
    ((A.smooth n).of_le (by simp)) ((B.smooth n).of_le (by simp))
    (A.value n) (B.value n) (A.gradient n) (B.gradient n)
    (A.value_ae n) (B.value_ae n) (A.gradient_ae n) (B.gradient_ae n)

/-- Agreement with actual sphere restriction for any C¹ representative,
not only for the C∞ approximants used to construct the trace. -/
theorem trace_eq_smoothTrace (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f)
    (hq : q =ᵐ[domainMeasure (ball c r)] f)
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient f) :
    trace c hr q D hweak = smoothTrace c r f hf := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hweak
  have hdist : Tendsto (fun n => dist (A.boundary n) (smoothTrace c r f hf)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun n => smoothTrace_dist_le c hr (A.field n) f ((A.smooth n).of_le (by simp)) hf
        (A.value n) q (A.gradient n) D (A.value_ae n) hq (A.gradient_ae n) hD)
    simpa only [zero_add, mul_zero] using
      ((tendsto_iff_dist_tendsto_zero.mp A.value_tendsto).add
        (tendsto_iff_dist_tendsto_zero.mp A.gradient_tendsto)).const_mul (traceConstant r)
  exact tendsto_nhds_unique (trace_isTrace c hr q D hweak A)
    (tendsto_iff_dist_tendsto_zero.mpr hdist)

end
end YangMillsUniqueness.Spatial.WeakBallTrace
