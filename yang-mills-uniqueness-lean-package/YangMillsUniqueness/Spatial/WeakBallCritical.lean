import YangMillsUniqueness.Spatial.SmoothBallSobolev
import YangMillsUniqueness.Spatial.WeakBallTrace
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction

/-!
# Full H1-to-L4 continuity and actual critical smooth approximation

The proved inhomogeneous ball Sobolev estimate constructs an L4
representative of every actual weak H1 matrix pair. Its difference bound
upgrades strong graph convergence to strong L4 convergence. Thus the
constructed smooth approximants converge in the critical norm as well
as both L2 graph components, without a mean-zero hypothesis.
-/

namespace YangMillsUniqueness.Spatial.WeakBallCritical

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakBallTrace
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem memLp_four (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : MemLp q 4 (domainMeasure (ball c r)) := by
  have hb := WeakBallSobolevTransfer.weak_ball_inhomogeneous c hr
    SmoothBallSobolev.smoothConstant.coe_nonneg (SmoothBallSobolev.smoothInhomogeneousEstimate rank c r) q D hw
  exact hb.trans_lt ENNReal.ofReal_lt_top

def valueFour (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  (memLp_four c hr q D hw).toLp q

theorem valueFour_ae (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : valueFour c hr q D hw =ᵐ[domainMeasure (ball c r)] q :=
  (memLp_four c hr q D hw).coeFn_toLp

theorem norm_valueFour_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    ‖valueFour c hr q D hw‖ ≤ (SmoothBallSobolev.smoothConstant : ℝ) * (‖D‖ + (2/r)*‖q‖) := by
  rw [valueFour, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (WeakBallSobolevTransfer.weak_ball_inhomogeneous c hr SmoothBallSobolev.smoothConstant.coe_nonneg
      (SmoothBallSobolev.smoothInhomogeneousEstimate rank c r) q D hw)

theorem norm_difference_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : WeakGradient (ball c r) q D) (hv : WeakGradient (ball c r) v E)
    (a b : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] q) (hb : b =ᵐ[domainMeasure (ball c r)] v) :
    ‖a-b‖ ≤ (SmoothBallSobolev.smoothConstant : ℝ) * (‖D-E‖ + (2/r)*‖q-v‖) := by
  have hw := WeakCoulombSubtraction.weakGradient_lp_sub q v D E hq hv
  have he : a-b = valueFour c hr (q-v) (D-E) hw := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_sub q v,
      valueFour_ae c hr (q-v) (D-E) hw, ha, hb] with x hx hy hz hax hbx
    rw [hx, hz, hy]
    change a x - b x = q x - v x
    rw [hax, hbx]
  rw [he]
  exact norm_valueFour_le c hr (q-v) (D-E) hw

theorem tendsto_four_of_graph_tendsto {ι : Type*} {l : Filter ι}
    (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (q₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : ∀ n, WeakGradient (ball c r) (q n) (D n)) (h₀ : WeakGradient (ball c r) q₀ D₀)
    (a : ι → Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)))
    (a₀ : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)))
    (ha : ∀ n, a n =ᵐ[domainMeasure (ball c r)] q n) (ha₀ : a₀ =ᵐ[domainMeasure (ball c r)] q₀)
    (hqlim : Tendsto q l (𝓝 q₀)) (hDlim : Tendsto D l (𝓝 D₀)) : Tendsto a l (𝓝 a₀) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hqnorm := tendsto_iff_norm_sub_tendsto_zero.mp hqlim
  have hDnorm := tendsto_iff_norm_sub_tendsto_zero.mp hDlim
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_difference_le c hr (q n) q₀ (D n) D₀ (hq n) h₀ (a n) a₀ (ha n) ha₀)
  simpa only [mul_zero, zero_add] using
    (hDnorm.add (hqnorm.const_mul (2/r))).const_mul (SmoothBallSobolev.smoothConstant : ℝ)

structure CriticalApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) extends SmoothApproximation c r q D where
  four : ℕ → Lp (MatrixFiber rank) 4 (domainMeasure (ball c r))
  four_ae : ∀ n, four n =ᵐ[domainMeasure (ball c r)] field n
  four_tendsto : Tendsto four atTop (𝓝 (valueFour c hr q D hw))

theorem nonempty_criticalApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : Nonempty (CriticalApproximation c hr q D hw) := by
  obtain ⟨B⟩ := nonempty_smoothApproximation c hr q D hw
  have hB (n : ℕ) : WeakGradient (ball c r) (B.value n) (B.gradient n) :=
    SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient ((B.smooth n).of_le (by simp)) _)
      (B.value_ae n).symm (B.gradient_ae n).symm
  refine ⟨{ toSmoothApproximation := B
            four := fun n => valueFour c hr (B.value n) (B.gradient n) (hB n)
            four_ae := fun n => (valueFour_ae c hr _ _ (hB n)).trans (B.value_ae n)
            four_tendsto := ?_ }⟩
  exact tendsto_four_of_graph_tendsto c hr B.value B.gradient q D hB hw _ _
    (fun n => valueFour_ae c hr _ _ (hB n)) (valueFour_ae c hr q D hw)
      B.value_tendsto B.gradient_tendsto

end
end YangMillsUniqueness.Spatial.WeakBallCritical
