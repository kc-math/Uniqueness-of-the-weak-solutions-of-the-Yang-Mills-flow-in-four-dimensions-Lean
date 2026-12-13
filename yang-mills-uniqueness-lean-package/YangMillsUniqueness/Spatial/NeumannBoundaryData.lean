import YangMillsUniqueness.Spatial.NeumannFunctionalInverse
import YangMillsUniqueness.Spatial.SobolevMeanDecomposition

/-!
# The energy inverse with compatible interior and boundary data

The boundary space is the actual L2 space of unit sphere directions;
physical surface pairing is multiplied by r^3. Compatibility is the
literal matrix identity integral(f) + r^3 integral(g) = 0. It is equivalent
to the weak equation passing every constant test. With this compatibility,
the constructed mean-zero inverse solves the equation against every H1
test. Boundary data describe the weak conormal flux; no classical trace
of an arbitrary L2 vector field is asserted.
-/

namespace YangMillsUniqueness.Spatial.NeumannBoundaryData

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open SobolevTraceLinear SobolevMeanDecomposition WeakBallTrace Geometry.BallTraceEstimate
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

section Integral
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {rank : ℕ}

def integralL : Lp (MatrixFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ 2 2 ((memLp_const (1 : ℝ)).toLp _)

theorem integralL_apply (f : Lp (MatrixFiber rank) 2 μ) : integralL μ f = ∫ x, f x ∂μ := by
  rw [integralL, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (1 : ℝ)).coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx, one_smul]

theorem inner_const (f : Lp (MatrixFiber rank) 2 μ) (v : MatrixFiber rank) :
    inner ℝ f (Lp.const 2 μ v) = inner ℝ (integralL μ f) v := by
  rw [L2.inner_def, integralL_apply]
  calc
    (∫ x, inner ℝ (f x) (Lp.const 2 μ v x) ∂μ) = ∫ x, inner ℝ v (f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := v)] with x hx
      rw [hx, real_inner_comm]
      rfl
    _ = inner ℝ v (∫ x, f x ∂μ) := integral_inner ((Lp.memLp f).integrable (by norm_num)) v
    _ = _ := real_inner_comm _ _
end Integral

variable {rank : ℕ} {c : Domain} {r : ℝ}

abbrev Data (rank : ℕ) (c : Domain) (r : ℝ) :=
  Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) × BoundaryL2 rank

def compatibility : Data rank c r →L[ℝ] MatrixFiber rank :=
  (integralL (domainMeasure (ball c r))).comp (ContinuousLinearMap.fst ℝ _ _) +
    r^3 • (integralL sphereMeasure).comp (ContinuousLinearMap.snd ℝ _ _)

theorem compatibility_apply (d : Data rank c r) :
    compatibility d = (∫ x, d.1 x ∂domainMeasure (ball c r)) + r^3 • ∫ θ, d.2 θ ∂sphereMeasure := by
  simp only [compatibility, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
    integralL_apply]

def compatibleData : Submodule ℝ (Data rank c r) := LinearMap.ker (compatibility (rank := rank) (c := c) (r := r)).toLinearMap

theorem compatibleData_isClosed : IsClosed (compatibleData (rank := rank) (c := c) (r := r) : Set (Data rank c r)) :=
  (compatibility (rank := rank) (c := c) (r := r)).isClosed_ker

def load (hr : 0 < r) : Data rank c r →L[ℝ] StrongDual ℝ (Space rank c r) :=
  (((ContinuousLinearMap.compL ℝ (Space rank c r)
    (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) ℝ).flip graphValue).comp
      (innerSL ℝ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
        StrongDual ℝ (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))))).comp
      (ContinuousLinearMap.fst ℝ (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) (BoundaryL2 rank)) +
    r^3 • (((ContinuousLinearMap.compL ℝ (Space rank c r) (BoundaryL2 rank) ℝ).flip (traceL hr)).comp
      (innerSL ℝ : BoundaryL2 rank →L[ℝ] StrongDual ℝ (BoundaryL2 rank))).comp
      (ContinuousLinearMap.snd ℝ (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) (BoundaryL2 rank))

theorem load_apply (hr : 0 < r) (d : Data rank c r) (w : Space rank c r) :
    load hr d w = inner ℝ d.1 (graphValue w) + r^3 * inner ℝ d.2 (traceL hr w) := by
  simp [load]

def meanLoad (hr : 0 < r) : Data rank c r →L[ℝ] StrongDual ℝ (MeanZeroSpace (rank := rank) (ball c r)) :=
  ((ContinuousLinearMap.compL ℝ (MeanZeroSpace (rank := rank) (ball c r)) (Space rank c r) ℝ).flip meanInclusion).comp (load hr)

theorem meanLoad_apply (hr : 0 < r) (d : Data rank c r) (w : MeanZeroSpace (rank := rank) (ball c r)) :
    meanLoad hr d w = inner ℝ d.1 (value (ball c r) w) + r^3 * inner ℝ d.2 (meanTraceL hr w) := by
  change load hr d (meanInclusion w) = _
  rw [load_apply]
  rfl

theorem load_constant (hr : 0 < r) (d : Data rank c r) (v : MatrixFiber rank) :
    load hr d (constant v) = inner ℝ (compatibility d) v := by
  rw [load_apply, graphValue_constant, traceL_constant, inner_const, inner_const]
  simp only [compatibility, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
    inner_add_left, real_inner_smul_left]

theorem compatibility_iff_constant_tests (hr : 0 < r) (d : Data rank c r) :
    compatibility d = 0 ↔ ∀ v : MatrixFiber rank, load hr d (constant v) = 0 := by
  simp only [load_constant]
  constructor
  · intro h v
    rw [h, inner_zero_left]
  · intro h
    exact (inner_self_eq_zero.mp (h (compatibility d)))

def flux {C : ℝ} (hS : StrongCriticalBound (rank := rank) (ball c r) C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (u : MeanZeroSpace (rank := rank) (ball c r)) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  gradient (ball c r) u + WeakNeumannSolver.bracketL (domainMeasure (ball c r)) a (valueL4L (ball c r) hS hC u)

theorem flux_mean_test {C : ℝ} (hS : StrongCriticalBound (rank := rank) (ball c r) C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (u w : MeanZeroSpace (rank := rank) (ball c r)) :
    inner ℝ (flux hS hC a u) (gradient (ball c r) w) = form (ball c r) hS hC a u w := by
  rw [form_apply, flux, inner_add_left, valueL4L_apply]

theorem full_tests_iff (hr : 0 < r) {C : ℝ}
    (hS : StrongCriticalBound (rank := rank) (ball c r) C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (u : MeanZeroSpace (rank := rank) (ball c r)) (d : Data rank c r) :
    (∀ w : Space rank c r, inner ℝ (flux hS hC a u) (graphGradient w) = load hr d w) ↔
      compatibility d = 0 ∧ ∀ w, form (ball c r) hS hC a u w = meanLoad hr d w := by
  constructor
  · intro h
    refine ⟨(compatibility_iff_constant_tests hr d).mpr (fun v => ?_), ?_⟩
    · have hv := h (constant v)
      simpa only [graphGradient_constant, inner_zero_right] using hv.symm
    · intro w
      have hw := h (meanInclusion w)
      change inner ℝ (flux hS hC a u) (gradient (ball c r) w) = meanLoad hr d w at hw
      rw [flux_mean_test] at hw
      exact hw
  · rintro ⟨hcomp, hmean⟩ w
    have hc := hmean (center w)
    rw [← flux_mean_test, gradient_center] at hc
    change inner ℝ (flux hS hC a u) (graphGradient w) = _ at hc
    rw [show meanLoad hr d (center w) = load hr d (meanInclusion (center w)) from rfl,
      meanInclusion_center, map_sub, load_constant, hcomp, inner_zero_left, sub_zero] at hc
    exact hc

variable {P C : ℝ}
    (hP : MeanZeroPoincare (rank := rank) (ball c r) P) (hP₀ : 0 ≤ P)
    (hS : StrongCriticalBound (rank := rank) (ball c r) C) (hC : 0 ≤ C)

def inverse (hr : 0 < r) (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : 2*C*‖a‖ < 1) : Data rank c r →L[ℝ] MeanZeroSpace (rank := rank) (ball c r) :=
  (NeumannFunctionalInverse.inverse (ball c r) hP hP₀ hS hC a ha).comp (meanLoad hr)

theorem inverse_full_spec (hr : 0 < r) (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : 2*C*‖a‖ < 1) (d : Data rank c r) (hd : compatibility d = 0) (w : Space rank c r) :
    inner ℝ (flux hS hC a (inverse hP hP₀ hS hC hr a ha d)) (graphGradient w) = load hr d w := by
  apply (full_tests_iff hr hS hC a _ d).mpr ⟨hd, ?_⟩ w
  exact NeumannFunctionalInverse.inverse_spec (ball c r) hP hP₀ hS hC a ha (meanLoad hr d)

theorem inverse_unique (hr : 0 < r) (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : 2*C*‖a‖ < 1) (d : Data rank c r) {u : MeanZeroSpace (rank := rank) (ball c r)}
    (hu : ∀ w : Space rank c r, inner ℝ (flux hS hC a u) (graphGradient w) = load hr d w) :
    u = inverse hP hP₀ hS hC hr a ha d := by
  exact NeumannFunctionalInverse.inverse_unique (ball c r) hP hP₀ hS hC a ha (meanLoad hr d)
    ((full_tests_iff hr hS hC a u d).mp hu).2

theorem norm_meanLoad_le (hr : 0 < r) (d : Data rank c r) :
    ‖meanLoad hr d‖ ≤ ‖d.1‖ + r^3*(2*traceConstant r)*‖d.2‖ := by
  have hT : 0 ≤ traceConstant r := Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hv : ‖value (ball c r) w‖ ≤ ‖w‖ := WithLp.norm_fst_le (p := 2)
    (α := Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (β := Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) w.val
  have ht := norm_traceValue_le hr (meanInclusion w)
  change ‖meanTraceL hr w‖ ≤ (2*traceConstant r)*‖w‖ at ht
  rw [meanLoad_apply]
  calc
    ‖inner ℝ d.1 (value (ball c r) w) + r^3*inner ℝ d.2 (meanTraceL hr w)‖ ≤
        ‖inner ℝ d.1 (value (ball c r) w)‖ + ‖r^3*inner ℝ d.2 (meanTraceL hr w)‖ := norm_add_le _ _
    _ ≤ ‖d.1‖*‖value (ball c r) w‖ + r^3*(‖d.2‖*‖meanTraceL hr w‖) := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hr 3)]
      exact add_le_add (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
    _ ≤ ‖d.1‖*‖w‖ + r^3*(‖d.2‖*((2*traceConstant r)*‖w‖)) :=
      add_le_add (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) (by positivity))
    _ = (‖d.1‖+r^3*(2*traceConstant r)*‖d.2‖)*‖w‖ := by ring

theorem norm_inverse_data_le (hr : 0 < r)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (ha : 2*C*‖a‖ < 1)
    (d : Data rank c r) : ‖inverse hP hP₀ hS hC hr a ha d‖ ≤
      ((1+P^2)/(1-2*C*‖a‖))*(‖d.1‖+r^3*(2*traceConstant r)*‖d.2‖) := by
  have hk : 0 < 1-2*C*‖a‖ := by linarith
  exact (NeumannFunctionalInverse.norm_solution_le (ball c r) hP hP₀ hS hC a ha (meanLoad hr d)).trans
    (mul_le_mul_of_nonneg_left (norm_meanLoad_le hr d) (by positivity))

def ballInverse (hr : 0 < r)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : 34*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖ < 1) :
    Data rank c r →L[ℝ] MeanZeroSpace (rank := rank) (ball c r) :=
  inverse (WeakBallPoincare.meanZeroPoincare_ball c hr) (by positivity)
    (SmoothBallSobolev.strongCriticalBound_ball rank c hr) (by positivity) hr a (by nlinarith [ha])

theorem ballInverse_full_spec (hr : 0 < r)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : 34*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖ < 1)
    (d : Data rank c r) (hd : compatibility d = 0) (w : Space rank c r) :
    inner ℝ (flux (SmoothBallSobolev.strongCriticalBound_ball rank c hr) (by positivity) a
      (ballInverse hr a ha d)) (graphGradient w) = load hr d w :=
  inverse_full_spec (WeakBallPoincare.meanZeroPoincare_ball c hr) (by positivity)
    (SmoothBallSobolev.strongCriticalBound_ball rank c hr) (by positivity) hr a _ d hd w

theorem norm_ballInverse_data_le (hr : 0 < r)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : 34*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖ < 1) (d : Data rank c r) :
    ‖ballInverse hr a ha d‖ ≤ ((1+(8*r)^2)/(1-34*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖))*
      (‖d.1‖+r^3*(2*traceConstant r)*‖d.2‖) := by
  have h := norm_inverse_data_le (WeakBallPoincare.meanZeroPoincare_ball c hr) (by positivity)
    (SmoothBallSobolev.strongCriticalBound_ball rank c hr) (by positivity) hr a
      (show 2*(17*(SmoothBallSobolev.smoothConstant : ℝ))*‖a‖ < 1 by nlinarith [ha]) d
  simpa only [ballInverse, show 2 * (17 * (SmoothBallSobolev.smoothConstant : ℝ)) =
    34 * (SmoothBallSobolev.smoothConstant : ℝ) by ring] using h

end
end YangMillsUniqueness.Spatial.NeumannBoundaryData
