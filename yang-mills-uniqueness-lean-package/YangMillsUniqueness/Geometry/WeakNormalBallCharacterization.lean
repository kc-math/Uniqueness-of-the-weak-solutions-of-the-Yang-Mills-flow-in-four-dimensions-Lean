import YangMillsUniqueness.Geometry.WeakNormalBallTrace
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
import YangMillsUniqueness.Spatial.WeakBallPoincare

/-!
# Full characterization of the weak normal Coulomb condition

For genuine weak Sobolev one-forms on a Euclidean four-ball, the full test
identity is equivalent to zero weak divergence and zero canonical normal
trace. Compactly supported tests first recover the actual divergence;
the previously proved boundary Green identity then recovers its trace.
-/

namespace YangMillsUniqueness.Geometry.WeakNormalBallCharacterization

noncomputable section
open MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment BallPoincare BallTraceEstimate WeakBallTrace WeakBallGreen
open WeakNormalBallTrace
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance ballFinite (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) := ⟨by
  change volume.restrict (ball c r) univ < (⊤ : ℝ≥0∞)
  rw [Measure.restrict_apply_univ]
  exact isBounded_ball.measure_lt_top⟩

variable {rank : ℕ}

private theorem memLp_ball_of_continuous {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) {f : Domain → V} (hf : Continuous f) :
    MemLp f 2 (domainMeasure (ball c r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) 2).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

/-- The full weak normal Coulomb test identity forces the actual L2
divergence to vanish. No divergence premise is needed here. -/
theorem weakDivergence_eq_zero_of_weakNormalCoulomb (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) : weakDivergence D = 0 := by
  let μ := domainMeasure (ball c r)
  let d := weakDivergence D
  have hdi : Integrable d μ := (Lp.memLp d).integrable (by norm_num)
  have hz : ∀ᵐ x ∂μ, x ∈ ball c r → d x = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdi.locallyIntegrable.locallyIntegrableOn (ball c r))
    intro φ hφ _hs hsupport
    have hφLp := memLp_ball_of_continuous c r hφ.continuous
    have hIφ : Integrable (fun x => φ x • d x) μ :=
      WeakSobolevClosed.scalarTest_integrable (ball c r) φ hφLp d
    let m := ∫ x, φ x • d x ∂μ
    let f : Domain → MatrixFiber rank := fun x => φ x • m
    have hf : ContDiff ℝ 1 f := (hφ.of_le (by simp)).smul contDiff_const
    have hfLp := memLp_ball_of_continuous c r hf.continuous
    have hGLp := memLp_ball_of_continuous c r (continuous_coordinateGradient hf)
    let v := hfLp.toLp f
    let G := hGLp.toLp (coordinateGradient f)
    have hw : WeakGradient (ball c r) v G :=
      SmoothWeakGradient.weakGradient_congr (SmoothWeakGradient.weakGradient_coordinateGradient hf _)
        hfLp.coeFn_toLp.symm hGLp.coeFn_toLp.symm
    have hI : Integrable (fun x => inner ℝ (coefficientField q x) (coordinateGradient f x)) μ :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (coefficientField_memLp q) hGLp)
    have htest := hC f (coordinateGradient f)
      ⟨hfLp, hGLp, SmoothWeakGradient.weakGradient_coordinateGradient hf _⟩ hI
    have hp : gradientPairing q G = 0 := by
      rw [gradientPairing_eq_integral]
      refine (integral_congr_ae ?_).trans htest
      filter_upwards [hGLp.coeFn_toLp] with x hx
      rw [hx]
    have hboundary : smoothTrace c r f hf = 0 := by
      apply Lp.ext
      filter_upwards [smoothTrace_coe_ae c r f hf, Lp.coeFn_zero (MatrixFiber rank) 2 sphereMeasure]
        with θ hθ hzero
      rw [hθ, hzero]
      change φ (c + r • θ.1) • m = 0
      have hn : ‖(θ : Domain)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.prop
      have hout : c + r • θ.1 ∉ ball c r := by
        simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr, hn, mul_one, lt_self_iff_false, not_false_eq_true]
      rw [image_eq_zero_of_notMem_tsupport (fun hx => hout (hsupport hx)), zero_smul]
    have he := WeakNormalBallTrace.green c hr q D hq v G hw
    rw [hp, trace_eq_smoothTrace c hr v G hw f hf hfLp.coeFn_toLp hGLp.coeFn_toLp,
      hboundary, inner_zero_right, mul_zero, zero_add] at he
    have hp' : inner ℝ d v = inner ℝ m m := by
      calc
        _ = ∫ x, inner ℝ (d x) (f x) ∂μ :=
          inner_eq_integral_of_ae (EventuallyEq.refl _ _) hfLp.coeFn_toLp
        _ = ∫ x, inner ℝ m (φ x • d x) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            simp only [f, real_inner_smul_right]
            rw [real_inner_comm (d x) m]
        _ = _ := (innerSL ℝ m).integral_comp_comm hIφ
    rw [hp'] at he
    exact inner_self_eq_zero.mp he
  apply Lp.ext
  filter_upwards [hz, ae_restrict_mem (μ := (volume : Measure Domain)) measurableSet_ball,
    Lp.coeFn_zero (MatrixFiber rank) 2 μ] with x hx hball hzero
  exact (hx hball).trans hzero.symm

/-- The paper's full weak normal Coulomb test identity has exactly its
expected divergence and boundary-trace meaning for W1,2 one-forms. -/
theorem weakNormalCoulomb_iff (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    WeakNormalCoulomb (ball c r) (coefficientField q) ↔
      weakDivergence D = 0 ∧ normalTrace c hr q D hq = 0 := by
  constructor
  · intro hC
    have hd := weakDivergence_eq_zero_of_weakNormalCoulomb c hr q D hq hC
    exact ⟨hd, (weakNormalCoulomb_iff_normalTrace_eq_zero c hr q D hq hd).mp hC⟩
  · rintro ⟨hd, hν⟩
    exact weakNormalCoulomb_of_normalTrace_eq_zero c hr q D hq hd hν

/-- Every L2 coefficient of a weak normal Coulomb field has zero ordinary
mean. Coordinate potentials are admissible even at the boundary. -/
theorem integral_coefficient_eq_zero (c : Domain) (r : ℝ)
    (q : Values (rank := rank) c r)
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) (i : Fin 4) :
    (∫ x in ball c r, q i x) = 0 := by
  let m := ∫ x in ball c r, q i x
  let f : Domain → MatrixFiber rank := fun x => (x - c) i • m
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i
  have hf : ContDiff ℝ 1 f := (P.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
  have hd (x : Domain) (j : Fin 4) : coordinateGradient f x j = if i = j then m else 0 := by
    have hp : HasFDerivAt (fun y : Domain => (y - c) i) P x := by
      simpa only [P, ContinuousLinearMap.comp_id, Function.comp_def, id_eq, PiLp.proj_apply] using
        P.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c)
    change fderiv ℝ f x (BallFluxSign.e j) = _
    rw [(hp.smul_const m).fderiv, ContinuousLinearMap.smulRight_apply]
    change (BallFluxSign.e j) i • m = _
    simp [BallFluxSign.e, PiLp.single_apply]
  have hfLp := memLp_ball_of_continuous c r hf.continuous
  have hGLp := memLp_ball_of_continuous c r (continuous_coordinateGradient hf)
  have hI : Integrable (fun x => inner ℝ (coefficientField q x) (coordinateGradient f x))
      (domainMeasure (ball c r)) :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (coefficientField_memLp q) hGLp)
  have hz := hC f (coordinateGradient f)
    ⟨hfLp, hGLp, SmoothWeakGradient.weakGradient_coordinateGradient hf _⟩ hI
  have he (x : Domain) : inner ℝ (coefficientField q x) (coordinateGradient f x) =
      inner ℝ m (q i x) := by
    rw [PiLp.inner_apply]
    change (∑ j, inner ℝ (q j x) (coordinateGradient f x j)) = _
    have ht (j : Fin 4) : inner ℝ (q j x) (coordinateGradient f x j) =
        if i = j then inner ℝ (q j x) m else 0 := by
      by_cases h : i = j
      · simp only [hd, ite_eq_left h]
      · simp only [hd, ite_eq_right h, inner_zero_right]
    simp only [ht]
    simpa using (real_inner_comm (q i x) m).symm
  simp_rw [he] at hz
  have hi : Integrable (q i) (domainMeasure (ball c r)) := (Lp.memLp (q i)).integrable (by norm_num)
  have hm := (innerSL ℝ m).integral_comp_comm hi
  change (∫ x, inner ℝ m (q i x) ∂domainMeasure (ball c r)) = inner ℝ m m at hm
  rw [hm] at hz
  exact inner_self_eq_zero.mp hz

/-- Scaled ordinary Poincare for each coefficient of an actual weak
normal Coulomb one-form. No smoothness of the coefficients is assumed. -/
theorem coefficient_norm_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) (i : Fin 4) :
    ‖q i‖ ≤ 8 * r * ‖D i‖ :=
  WeakBallPoincare.meanZeroPoincare_ball c hr (q i) (D i) (hq i)
    (integral_coefficient_eq_zero c r q hC i)

end
end YangMillsUniqueness.Geometry.WeakNormalBallCharacterization
