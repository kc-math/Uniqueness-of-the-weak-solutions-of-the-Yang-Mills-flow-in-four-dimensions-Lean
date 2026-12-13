import YangMillsUniqueness.Spatial.WeakChainData
import YangMillsUniqueness.Spatial.WeakBallTrace
import YangMillsUniqueness.Spatial.WeakGradientL1
import YangMillsUniqueness.Analysis.FiniteMeasureLp

/-!
# The actual bounded-derivative C1 weak chain rule

Every genuine W1,2 matrix pair on a Euclidean four-ball obeys the chain
rule for a C1 matrix map with bounded derivative. Actual smooth graph
approximation, constructed L2 compositions and the proved strong closure
of distributional derivatives give the result without a Sobolev chain
rule premise.
-/

namespace YangMillsUniqueness.Spatial.WeakChainRule

noncomputable section
open MeasureTheory Geometry Filter Set Metric
open WeakCoulombAlignment WeakBallTrace
open scoped ENNReal Topology NNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem weakGradient_of_tendsto_two {ι : Type*} {l : Filter ι} [NeBot l]
    {q : ι → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    {q₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    (hw : ∀ᶠ n in l, WeakGradient (ball c r) (q n) (D n))
    (hq : Tendsto q l (𝓝 q₀)) (hD : Tendsto D l (𝓝 D₀)) : WeakGradient (ball c r) q₀ D₀ := by
  have hgrad : ∀ᶠ n in l, WeakGradient (ball c r)
      (FiniteMeasureLp.twoToOne (domainMeasure (ball c r)) (q n))
      (FiniteMeasureLp.twoToOne (domainMeasure (ball c r)) (D n)) := by
    filter_upwards [hw] with n hn
    exact SmoothWeakGradient.weakGradient_congr hn
      (FiniteMeasureLp.twoToOne_ae _ (q n)).symm (FiniteMeasureLp.twoToOne_ae _ (D n)).symm
  exact SmoothWeakGradient.weakGradient_congr
    (WeakGradientL1.weakGradient_of_tendsto hgrad
      (((FiniteMeasureLp.twoToOne (domainMeasure (ball c r))).continuous.tendsto _).comp hq)
      (((FiniteMeasureLp.twoToOne (domainMeasure (ball c r))).continuous.tendsto _).comp hD))
    (FiniteMeasureLp.twoToOne_ae _ q₀) (FiniteMeasureLp.twoToOne_ae _ D₀)

theorem weakGradient_comp (hr : 0 < r)
    (F : MatrixFiber rank → MatrixFiber rank) (hF : ContDiff ℝ 1 F)
    (K : ℝ≥0) (hB : ∀ X, ‖fderiv ℝ F X‖ ≤ (K : ℝ))
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    WeakGradient (ball c r) (fun x => F (q x)) (fun x => WeakChainData.differential F (q x) (D x)) := by
  obtain ⟨B⟩ := nonempty_smoothApproximation c hr q D hw
  have hqn : Tendsto (fun n => WeakChainData.value F hF K hB (B.value n)) atTop
      (𝓝 (WeakChainData.value F hF K hB q)) :=
    ((WeakChainData.continuous_value F hF K hB).tendsto _).comp B.value_tendsto
  have hDn := WeakChainData.tendsto_gradient F hF K hB B.value_tendsto B.gradient_tendsto
  have hgrad (n : ℕ) : WeakGradient (ball c r) (WeakChainData.value F hF K hB (B.value n))
      (WeakChainData.gradient F hF K hB (B.value n) (B.gradient n)) := by
    have hs : ContDiff ℝ 1 (fun x => F (B.field n x)) := hF.comp ((B.smooth n).of_le (by simp))
    apply SmoothWeakGradient.weakGradient_congr (SmoothWeakGradient.weakGradient_coordinateGradient hs (ball c r))
    · filter_upwards [WeakChainData.value_ae F hF K hB (B.value n), B.value_ae n] with x hx hv
      exact (hx.trans (congrArg F hv)).symm
    · filter_upwards [WeakChainData.gradient_ae F hF K hB (B.value n) (B.gradient n),
        B.value_ae n, B.gradient_ae n] with x hx hv hd
      rw [hx, hv, hd]
      ext i
      change BallPoincare.coordinateGradient (fun y => F (B.field n y)) x i =
        fderiv ℝ F (B.field n x) (BallPoincare.coordinateGradient (B.field n) x i)
      simp only [SmoothWeakGradient.coordinateGradient_apply]
      exact congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L (EuclideanSpace.single i 1))
        (fderiv_comp x (hF.differentiable (by simp) _) ((B.smooth n).differentiable (by simp) _))
  exact SmoothWeakGradient.weakGradient_congr
    (weakGradient_of_tendsto_two (Eventually.of_forall hgrad) hqn hDn)
    (WeakChainData.value_ae F hF K hB q) (WeakChainData.gradient_ae F hF K hB q D)

end
end YangMillsUniqueness.Spatial.WeakChainRule
