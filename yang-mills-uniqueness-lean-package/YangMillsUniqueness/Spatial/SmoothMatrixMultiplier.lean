import YangMillsUniqueness.Spatial.SmoothBallMultiplier
import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment
import YangMillsUniqueness.Geometry.MatrixAlgebra
import YangMillsUniqueness.Geometry.CoordinateGauge

/-!
# Smooth right matrix multiplication of actual weak gauge maps

All multiplication operators are bounded maps between genuine L2
classes. The full weak product rule d(qQ) = (dq)Q + q(dQ) follows by
smooth graph approximation on the ball. The differentiated matrix term
is retained, including for variations nonzero on the boundary.
-/

namespace YangMillsUniqueness.Spatial.SmoothMatrixMultiplier

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallTrace
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

def rightCoefficients : MatrixFiber rank →L[ℝ] CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  (CoefficientFiber.adjointLeftBilin.comp (mapCoefficientsCLM MatrixFiber.transposeL)).flip

@[simp] theorem rightCoefficients_apply (Q : MatrixFiber rank) (D : CoefficientFiber rank)
    (i : Fin 4) : rightCoefficients Q D i = D i * Q := by
  change MatrixFiber.transpose (MatrixFiber.transpose (D i)) * Q = _
  rw [MatrixFiber.transpose_transpose]

def rightValue (c : Domain) (r : ℝ) (Q : Domain → MatrixFiber rank) (hQ : Continuous Q) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
      Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).flip.holderL (domainMeasure (ball c r)) ∞ 2 2
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r hQ).toLp Q)

theorem rightValue_ae (c : Domain) (r : ℝ) (Q : Domain → MatrixFiber rank) (hQ : Continuous Q)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    rightValue c r Q hQ q =ᵐ[domainMeasure (ball c r)] fun x => q x * Q x := by
  have ht := (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).flip.coeFn_holder (r := 2)
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r hQ).toLp Q) q
  change rightValue c r Q hQ q =ᵐ[domainMeasure (ball c r)] _ at ht
  filter_upwards [ht, (SmoothBallMultiplier.memLp_top_ball_of_continuous c r hQ).coeFn_toLp]
    with x hx hy
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', hy] using hx

def rightGradient (c : Domain) (r : ℝ) (Q : Domain → MatrixFiber rank) (hQ : Continuous Q) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
      Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  rightCoefficients.holderL (domainMeasure (ball c r)) ∞ 2 2
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r hQ).toLp Q)

theorem rightGradient_ae (c : Domain) (r : ℝ) (Q : Domain → MatrixFiber rank) (hQ : Continuous Q)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, rightGradient c r Q hQ D x i = D x i * Q x := by
  have ht := (rightCoefficients (rank := rank)).coeFn_holder (r := 2)
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r hQ).toLp Q) D
  change rightGradient c r Q hQ D =ᵐ[domainMeasure (ball c r)] _ at ht
  filter_upwards [ht, (SmoothBallMultiplier.memLp_top_ball_of_continuous c r hQ).coeFn_toLp]
    with x hx hy
  intro i
  rw [hx, hy, rightCoefficients_apply]

private theorem continuous_transposeGradient {Q : Domain → MatrixFiber rank} (hQ : ContDiff ℝ 1 Q) :
    Continuous (fun x => mapCoefficients MatrixFiber.transposeL (coordinateGradient Q x)) :=
  (mapCoefficientsCLM MatrixFiber.transposeL).continuous.comp (continuous_coordinateGradient hQ)

def derivativeTerm (c : Domain) (r : ℝ) (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
      Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  CoefficientFiber.adjointRightBilin.holderL (domainMeasure (ball c r)) ∞ 2 2
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r (continuous_transposeGradient hQ)).toLp
      (fun x => mapCoefficients MatrixFiber.transposeL (coordinateGradient Q x)))

theorem derivativeTerm_ae (c : Domain) (r : ℝ) (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      derivativeTerm c r Q hQ q x i = q x * coordinateGradient Q x i := by
  have ht := (CoefficientFiber.adjointRightBilin (rank := rank)).coeFn_holder (r := 2)
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r (continuous_transposeGradient hQ)).toLp
      (fun x => mapCoefficients MatrixFiber.transposeL (coordinateGradient Q x))) q
  change derivativeTerm c r Q hQ q =ᵐ[domainMeasure (ball c r)] _ at ht
  filter_upwards [ht,
    (SmoothBallMultiplier.memLp_top_ball_of_continuous c r (continuous_transposeGradient hQ)).coeFn_toLp]
    with x hx hy
  intro i
  rw [hx, hy]
  simp only [CoefficientFiber.adjointRightBilin_apply, CoefficientFiber.adjointRight_apply,
    mapCoefficients_apply, MatrixFiber.transposeL_apply, MatrixFiber.transpose_transpose]

def productGradient (c : Domain) (r : ℝ) (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  rightGradient c r Q hQ.continuous D + derivativeTerm c r Q hQ q

theorem productGradient_ae (c : Domain) (r : ℝ) (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      productGradient c r Q hQ q D x i = D x i * Q x + q x * coordinateGradient Q x i := by
  filter_upwards [Lp.coeFn_add (rightGradient c r Q hQ.continuous D) (derivativeTerm c r Q hQ q),
    rightGradient_ae c r Q hQ.continuous D, derivativeTerm_ae c r Q hQ q] with x hx hy hz
  intro i
  change (rightGradient c r Q hQ.continuous D + derivativeTerm c r Q hQ q :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) x i = _
  rw [hx]
  exact congrArg₂ (· + ·) (hy i) (hz i)

theorem coordinateGradient_mul (Q f : Domain → MatrixFiber rank) (hQ : ContDiff ℝ 1 Q)
    (hf : ContDiff ℝ 1 f) (x : Domain) (i : Fin 4) :
    coordinateGradient (fun y => f y * Q y) x i =
      coordinateGradient f x i * Q x + f x * coordinateGradient Q x i := by
  simp only [SmoothWeakGradient.coordinateGradient_apply]
  exact CoordinateGauge.Calculus.directional_mul (hf.differentiable (by simp) x)
    (hQ.differentiable (by simp) x) _

/-- The genuine weak product rule, constructed by strong approximation
of both components of the original Sobolev pair. -/
theorem weakGradient_product (c : Domain) {r : ℝ} (hr : 0 < r)
    (Q : Domain → MatrixFiber rank) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    WeakGradient (ball c r) (rightValue c r Q hQ.continuous q)
      (productGradient c r Q (hQ.of_le (by simp)) q D) := by
  obtain ⟨B⟩ := nonempty_smoothApproximation c hr q D hw
  let v := fun n => rightValue c r Q hQ.continuous (B.value n)
  let E := fun n => productGradient c r Q (hQ.of_le (by simp)) (B.value n) (B.gradient n)
  have hv : Tendsto v atTop (𝓝 (rightValue c r Q hQ.continuous q)) :=
    (rightValue c r Q hQ.continuous).continuous.tendsto _ |>.comp B.value_tendsto
  have hE : Tendsto E atTop (𝓝 (productGradient c r Q (hQ.of_le (by simp)) q D)) :=
    ((rightGradient c r Q hQ.continuous).continuous.tendsto _ |>.comp B.gradient_tendsto).add
      ((derivativeTerm c r Q (hQ.of_le (by simp))).continuous.tendsto _ |>.comp B.value_tendsto)
  apply WeakSobolevClosed.weakGradient_of_L2_tendsto (ball c r) v E _ hv hE
  intro n
  have hfn : ContDiff ℝ (⊤ : ℕ∞) (fun x => B.field n x * Q x) := (B.smooth n).mul hQ
  apply SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient (hfn.of_le (by simp)) _)
  · filter_upwards [rightValue_ae c r Q hQ.continuous (B.value n), B.value_ae n] with x hx hy
    exact (hx.trans (congrArg (· * Q x) hy)).symm
  · filter_upwards [productGradient_ae c r Q (hQ.of_le (by simp)) (B.value n) (B.gradient n),
      B.value_ae n, B.gradient_ae n] with x hx hy hz
    ext i
    rw [coordinateGradient_mul Q (B.field n) (hQ.of_le (by simp)) ((B.smooth n).of_le (by simp)),
      hx i, hy, hz]

end
end YangMillsUniqueness.Spatial.SmoothMatrixMultiplier
