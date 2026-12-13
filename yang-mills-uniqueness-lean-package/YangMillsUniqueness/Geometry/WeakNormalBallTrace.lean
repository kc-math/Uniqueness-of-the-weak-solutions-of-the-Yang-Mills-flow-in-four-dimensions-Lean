import YangMillsUniqueness.Geometry.WeakBallGreen
import YangMillsUniqueness.Geometry.WeakNormalBallGreen
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The normal trace of a weak Sobolev one-form on a ball

The normal trace is assembled from the constructed coefficient traces and
the actual unit normal. The divergence is the sum of the genuine weak
coordinate derivatives. Green's formula connects them to the full weak
normal Coulomb test identity.
-/

namespace YangMillsUniqueness.Geometry.WeakNormalBallTrace

noncomputable section
open MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment BallPoincare BallTraceEstimate WeakBallTrace WeakBallGreen
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ}

abbrev Values (c : Domain) (r : ℝ) :=
  Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))

abbrev Gradients (c : Domain) (r : ℝ) :=
  Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))

/-- The actual one-form represented by four L2 coefficient classes. -/
def coefficientField {c : Domain} {r : ℝ} (q : Values (rank := rank) c r)
    (x : Domain) : CoefficientFiber rank := WithLp.toLp 2 (fun i => q i x)

theorem coefficientField_memLp {c : Domain} {r : ℝ} (q : Values (rank := rank) c r) :
    MemLp (coefficientField q) 2 (domainMeasure (ball c r)) :=
  MemLp.of_eval_piLp (fun i => Lp.memLp (q i))

/-- The L2 divergence formed from the diagonal weak derivatives. -/
def weakDivergence {c : Domain} {r : ℝ} (D : Gradients (rank := rank) c r) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  ∑ i, WeakSobolevClosed.coefficientProjection (ball c r) i (D i)

/-- The canonical L2 trace paired with the outward unit normal. -/
def normalTrace (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i)) : BoundaryL2 rank :=
  ∑ i, normalMultiply i (trace c hr (q i) (D i) (hq i))

/-- Pairing the actual one-form with a weak potential gradient. -/
def gradientPairing {c : Domain} {r : ℝ} (q : Values (rank := rank) c r)
    (G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) : ℝ :=
  ∑ i, inner ℝ (q i) (WeakSobolevClosed.coefficientProjection (ball c r) i G)

theorem gradientPairing_eq_integral {c : Domain} {r : ℝ} (q : Values (rank := rank) c r)
    (G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    gradientPairing q G = ∫ x in ball c r, inner ℝ (coefficientField q x) (G x) := by
  have hi (i : Fin 4) : Integrable (fun x => inner ℝ (q i x) (G x i))
      (domainMeasure (ball c r)) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (q i)
      (WeakSobolevClosed.coefficientProjection (ball c r) i G)).congr
    filter_upwards [WeakSobolevClosed.coefficientProjection_ae (ball c r) i G] with x hx
    rw [hx]
  have he (i : Fin 4) :
      inner ℝ (q i) (WeakSobolevClosed.coefficientProjection (ball c r) i G) =
        ∫ x, inner ℝ (q i x) (G x i) ∂domainMeasure (ball c r) :=
    inner_eq_integral_of_ae (EventuallyEq.refl _ _)
      (WeakSobolevClosed.coefficientProjection_ae (ball c r) i G)
  simp only [gradientPairing, he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (PiLp.inner_apply (coefficientField q x) (G x)).symm

/-- Full Green identity for a genuine W1,2 one-form and W1,2 potential. -/
theorem green (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hv : WeakGradient (ball c r) v G) :
    gradientPairing q G + inner ℝ (weakDivergence D) v =
      r ^ 3 * inner ℝ (normalTrace c hr q D hq) (trace c hr v G hv) := by
  simp only [gradientPairing, weakDivergence, normalTrace, sum_inner, Finset.mul_sum,
    ← normalMultiply_inner, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => WeakBallGreen.directional c hr (q i) v (D i) G (hq i) hv i

/-- For a divergence-free weak Sobolev one-form, zero normal trace gives
the complete weak normal Coulomb condition, including boundary tests. -/
theorem weakNormalCoulomb_of_normalTrace_eq_zero (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hdiv : weakDivergence D = 0) (hν : normalTrace c hr q D hq = 0) :
    WeakNormalCoulomb (ball c r) (coefficientField q) := by
  intro v G htest _
  let v₂ := htest.function_memLp.toLp v
  let G₂ := htest.gradient_memLp.toLp G
  have hv : WeakGradient (ball c r) v₂ G₂ :=
    SmoothWeakGradient.weakGradient_congr htest.weak_gradient
      htest.function_memLp.coeFn_toLp.symm htest.gradient_memLp.coeFn_toLp.symm
  have he := green c hr q D hq v₂ G₂ hv
  rw [hdiv, hν, inner_zero_left, inner_zero_left, add_zero, mul_zero] at he
  rw [gradientPairing_eq_integral] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [htest.gradient_memLp.coeFn_toLp] with x hx
  rw [hx]

private theorem memLp_ball_of_continuous {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) {f : Domain → V} (hf : Continuous f) :
    MemLp f 2 (domainMeasure (ball c r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) 2).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

/-- The weak normal Coulomb identity and zero weak divergence force the
normal trace to be orthogonal to every actual smooth boundary test. -/
theorem normalTrace_inner_smooth_eq_zero (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hdiv : weakDivergence D = 0)
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q))
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    inner ℝ (normalTrace c hr q D hq) (smoothTrace c r f hf) = 0 := by
  have hfLp := memLp_ball_of_continuous c r hf.continuous
  have hGLp := memLp_ball_of_continuous c r (continuous_coordinateGradient hf)
  let v := hfLp.toLp f
  let G := hGLp.toLp (coordinateGradient f)
  have hw : WeakGradient (ball c r) v G :=
    SmoothWeakGradient.weakGradient_congr (SmoothWeakGradient.weakGradient_coordinateGradient hf _)
      hfLp.coeFn_toLp.symm hGLp.coeFn_toLp.symm
  have hI : Integrable (fun x => inner ℝ (coefficientField q x) (coordinateGradient f x))
      (domainMeasure (ball c r)) :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (coefficientField_memLp q) hGLp)
  have hzero := hC f (coordinateGradient f)
    ⟨hfLp, hGLp, SmoothWeakGradient.weakGradient_coordinateGradient hf _⟩ hI
  have hp : gradientPairing q G = 0 := by
    rw [gradientPairing_eq_integral]
    refine (integral_congr_ae ?_).trans hzero
    filter_upwards [hGLp.coeFn_toLp] with x hx
    rw [hx]
  have he := green c hr q D hq v G hw
  rw [hp, hdiv, inner_zero_left, zero_add,
    trace_eq_smoothTrace c hr v G hw f hf hfLp.coeFn_toLp hGLp.coeFn_toLp] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 3 hr.ne')

private theorem lp_sum_ae {ι Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure Ω}
    (s : Finset ι) (v : ι → Lp V 2 μ) :
    ((∑ i ∈ s, v i) : Lp V 2 μ) =ᵐ[μ] fun x => ∑ i ∈ s, v i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using Lp.coeFn_zero V 2 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with x hx hy
    simp only [hx, Pi.add_apply, hy]

/-- The constructed boundary class is literally the sum of coefficient
traces contracted with the unit outward normal, almost everywhere. -/
theorem normalTrace_ae (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    normalTrace c hr q D hq =ᵐ[sphereMeasure]
      fun θ => ∑ i, θ.1 i • trace c hr (q i) (D i) (hq i) θ := by
  have ha := ae_all_iff.mpr (fun i => normalMultiply_ae i (trace c hr (q i) (D i) (hq i)))
  filter_upwards [lp_sum_ae Finset.univ (fun i => normalMultiply i (trace c hr (q i) (D i) (hq i))),
    ha] with θ hsum hall
  rw [show normalTrace c hr q D hq = ∑ i, normalMultiply i (trace c hr (q i) (D i) (hq i)) from rfl,
    hsum]
  exact Finset.sum_congr rfl fun i _ => hall i

/-- A one-form's normal trace is a strong limit of genuine smooth
potential traces. This is proved directly from its four coefficient
approximations; no surjectivity of a trace map is assumed. -/
theorem exists_smooth_normalTrace_approximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    ∃ (f : ℕ → Domain → MatrixFiber rank) (hf : ∀ n, ContDiff ℝ 1 (f n)),
      Tendsto (fun n => smoothTrace c r (f n) (hf n)) atTop (𝓝 (normalTrace c hr q D hq)) := by
  let A : ∀ i, SmoothApproximation c r (q i) (D i) :=
    fun i => Classical.choice (nonempty_smoothApproximation c hr (q i) (D i) (hq i))
  let f : ℕ → Domain → MatrixFiber rank := fun n x =>
    ∑ i, (r⁻¹ * (x - c) i) • (A i).field n x
  have hf (n : ℕ) : ContDiff ℝ 1 (f n) := by
    apply ContDiff.sum
    intro i _
    exact (contDiff_const.mul ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).contDiff.comp
      (contDiff_id.sub contDiff_const))).smul ((A i).smooth n |>.of_le (by simp))
  let b : ℕ → BoundaryL2 rank := fun n => ∑ i, normalMultiply i ((A i).boundary n)
  have hb (n : ℕ) : smoothTrace c r (f n) (hf n) = b n := by
    have ha (i : Fin 4) : normalMultiply i ((A i).boundary n) =ᵐ[sphereMeasure]
        fun θ => θ.1 i • (A i).field n (c + r • θ.1) := by
      have he : (A i).boundary n =ᵐ[sphereMeasure] fun θ => (A i).field n (c + r • θ.1) :=
        smoothTrace_coe_ae c r ((A i).field n) (((A i).smooth n).of_le (by simp))
      filter_upwards [normalMultiply_ae i ((A i).boundary n), he] with θ hθ heθ
      rw [hθ, heθ]
    apply Lp.ext
    filter_upwards [smoothTrace_coe_ae c r (f n) (hf n),
      lp_sum_ae Finset.univ (fun i => normalMultiply i ((A i).boundary n)),
      ae_all_iff.mpr ha] with θ hθ hsum hall
    change _ = b n θ
    rw [hθ, hsum]
    dsimp only [f]
    apply Finset.sum_congr rfl
    intro i _
    rw [hall i]
    simp only [add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  refine ⟨f, hf, ?_⟩
  simp_rw [hb]
  exact tendsto_finsetSum Finset.univ fun i _ =>
    (normalMultiply i).continuous.tendsto _ |>.comp (trace_isTrace c hr (q i) (D i) (hq i) (A i))

/-- For an actual W1,2 one-form with zero weak divergence, the paper's
full weak normal Coulomb identity is equivalent to zero canonical L2
normal trace. -/
theorem weakNormalCoulomb_iff_normalTrace_eq_zero (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i)) (hdiv : weakDivergence D = 0) :
    WeakNormalCoulomb (ball c r) (coefficientField q) ↔ normalTrace c hr q D hq = 0 := by
  constructor
  · intro hC
    obtain ⟨f, hf, hlim⟩ := exists_smooth_normalTrace_approximation c hr q D hq
    have hz (n : ℕ) : inner ℝ (normalTrace c hr q D hq) (smoothTrace c r (f n) (hf n)) = 0 :=
      normalTrace_inner_smooth_eq_zero c hr q D hq hdiv hC (f n) (hf n)
    have ht : Tendsto (fun n => inner ℝ (normalTrace c hr q D hq) (smoothTrace c r (f n) (hf n)))
        atTop (𝓝 (inner ℝ (normalTrace c hr q D hq) (normalTrace c hr q D hq))) :=
      tendsto_const_nhds.inner hlim
    have hself : inner ℝ (normalTrace c hr q D hq) (normalTrace c hr q D hq) = 0 :=
      tendsto_nhds_unique ht
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz n).symm))
    exact inner_self_eq_zero.mp hself
  · exact weakNormalCoulomb_of_normalTrace_eq_zero c hr q D hq hdiv

end
end YangMillsUniqueness.Geometry.WeakNormalBallTrace
