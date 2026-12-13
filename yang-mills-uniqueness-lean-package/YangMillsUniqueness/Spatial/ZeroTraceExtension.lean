import YangMillsUniqueness.Geometry.WeakBallGreen

/-!
# Zero extension of actual zero-trace Sobolev fields

The zero trace is the canonical boundary L2 class constructed from smooth
density. The weak derivative of the zero extension is proved by Green's
formula. It is not assumed from the L2 zero-extension construction.
-/

namespace YangMillsUniqueness.Spatial.ZeroTraceExtension

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallTrace Geometry.WeakBallGreen
open scoped Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

private theorem memLp_ball_of_continuous {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) {f : Domain → V} (hf : Continuous f) :
    MemLp f 2 (domainMeasure (ball c r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) 2).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

/-- Zero canonical trace removes the boundary term even for tests that
do not vanish on the boundary. This is a genuine Bochner identity. -/
theorem integral_testDerivative_smul (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) (hτ : trace c hr q D hw = 0)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin 4) :
    Integrable (fun x => testDerivative φ x i • q x) (domainMeasure (ball c r)) ∧
    Integrable (fun x => φ x • D x i) (domainMeasure (ball c r)) ∧
    (∫ x, testDerivative φ x i • q x ∂domainMeasure (ball c r)) =
      -(∫ x, φ x • D x i ∂domainMeasure (ball c r)) := by
  have hφLp := memLp_ball_of_continuous c r hφ.continuous
  have hDerLp : MemLp (fun x => testDerivative φ x i) 2 (domainMeasure (ball c r)) :=
    memLp_ball_of_continuous c r ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hDiLp := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp D)
  have hI₁ : Integrable (fun x => testDerivative φ x i • q x) (domainMeasure (ball c r)) :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1 hDerLp (Lp.memLp q))
  have hI₂ : Integrable (fun x => φ x • D x i) (domainMeasure (ball c r)) :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1 hφLp hDiLp)
  refine ⟨hI₁, hI₂, ?_⟩
  apply ext_inner_left ℝ
  intro m
  let f : Domain → MatrixFiber rank := fun x => φ x • m
  have hf : ContDiff ℝ 1 f := hφ.smul contDiff_const
  have hfLp := memLp_ball_of_continuous c r hf.continuous
  have hGLp := memLp_ball_of_continuous c r (continuous_coordinateGradient hf)
  let v := hfLp.toLp f
  let G := hGLp.toLp (coordinateGradient f)
  have hwf : WeakGradient (ball c r) v G :=
    SmoothWeakGradient.weakGradient_congr (SmoothWeakGradient.weakGradient_coordinateGradient hf _)
      hfLp.coeFn_toLp.symm hGLp.coeFn_toLp.symm
  have hd (x : Domain) : coordinateGradient f x i = testDerivative φ x i • m := by
    rw [SmoothWeakGradient.coordinateGradient_apply,
      ((hφ.differentiable (by simp) x).hasFDerivAt.smul_const m).fderiv,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hPG : WeakSobolevClosed.coefficientProjection (ball c r) i G =ᵐ[domainMeasure (ball c r)]
      fun x => testDerivative φ x i • m := by
    filter_upwards [WeakSobolevClosed.coefficientProjection_ae (ball c r) i G, hGLp.coeFn_toLp]
      with x hx hy
    rw [hx, hy, hd]
  have he := Geometry.WeakBallGreen.directional c hr q v D G hw hwf i
  rw [hτ, inner_zero_left, mul_zero] at he
  have he₁ : inner ℝ q (WeakSobolevClosed.coefficientProjection (ball c r) i G) =
      inner ℝ m (∫ x, testDerivative φ x i • q x ∂domainMeasure (ball c r)) := by
    rw [inner_eq_integral_of_ae (EventuallyEq.refl _ _) hPG]
    calc
      _ = ∫ x, inner ℝ m (testDerivative φ x i • q x) ∂domainMeasure (ball c r) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          simp only [real_inner_smul_right]
          rw [real_inner_comm (q x) m]
      _ = _ := (innerSL ℝ m).integral_comp_comm hI₁
  have he₂ : inner ℝ (WeakSobolevClosed.coefficientProjection (ball c r) i D) v =
      inner ℝ m (∫ x, φ x • D x i ∂domainMeasure (ball c r)) := by
    rw [inner_eq_integral_of_ae (WeakSobolevClosed.coefficientProjection_ae (ball c r) i D)
      hfLp.coeFn_toLp]
    calc
      _ = ∫ x, inner ℝ m (φ x • D x i) ∂domainMeasure (ball c r) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          simp only [f, real_inner_smul_right]
          rw [real_inner_comm (D x i) m]
      _ = _ := (innerSL ℝ m).integral_comp_comm hI₂
  rw [he₁, he₂] at he
  rw [inner_neg_right]
  exact eq_neg_of_add_eq_zero_left he

/-- A zero-trace weak Sobolev pair extends by zero as an actual global
weak Sobolev pair. Both extensions are the previously constructed L2
classes, and the global identity uses all compact smooth tests. -/
theorem weakGradient_zeroExtension (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) (hτ : trace c hr q D hw = 0) :
    WeakGradient univ (WeakBallSmoothDensity.zeroExtension c r q)
      (WeakBallSmoothDensity.zeroExtension c r D) := by
  have hwraw : WeakGradient univ ((ball c r).indicator q) ((ball c r).indicator D) := by
    intro φ hφ _hs _hu i
    obtain ⟨hi₁, hi₂, he⟩ := integral_testDerivative_smul c hr q D hw hτ φ
      (hφ.of_le (by simp)) i
    have he₁ : (fun x => testDerivative φ x i • (ball c r).indicator q x) =
        (ball c r).indicator (fun x => testDerivative φ x i • q x) := by
      funext x
      by_cases hx : x ∈ ball c r <;> simp [hx]
    have he₂ : (fun x => φ x • ((ball c r).indicator D x) i) =
        (ball c r).indicator (fun x => φ x • D x i) := by
      funext x
      by_cases hx : x ∈ ball c r <;> simp [hx]
    simp only [domainMeasure, Measure.restrict_univ, he₁, he₂]
    exact ⟨(integrable_indicator_iff measurableSet_ball).mpr hi₁, (integrable_indicator_iff measurableSet_ball).mpr hi₂,
      by rw [integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]; exact he⟩
  apply SmoothWeakGradient.weakGradient_congr hwraw
  · simpa only [WeakBallSmoothDensity.zeroExtension, domainMeasure, Measure.restrict_univ] using
      (((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp q)).coeFn_toLp).symm
  · simpa only [WeakBallSmoothDensity.zeroExtension, domainMeasure, Measure.restrict_univ] using
      (((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp D)).coeFn_toLp).symm

end
end YangMillsUniqueness.Spatial.ZeroTraceExtension
