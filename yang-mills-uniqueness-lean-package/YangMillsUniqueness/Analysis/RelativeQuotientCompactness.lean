import YangMillsUniqueness.Analysis.RelativeGaugePath
import YangMillsUniqueness.Analysis.TimeSobolevInhomogeneous
import YangMillsUniqueness.Analysis.TimeSobolevCritical
import YangMillsUniqueness.Analysis.WeakBanachImage

/-!
# The same temporal generator as a limit of relative quotients

The actual relative quotients converge strongly to the logarithmic action
of the given time velocity. Their constructed spatial derivatives have
the sharp physical-velocity bound. Closedness constructs the derivative
of this same generator and retains its weak limiting filter. Finite
quotients get their critical representatives without a zero-mean premise.
-/

namespace YangMillsUniqueness.RelativeQuotientCompactness

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment RelativeGaugePath
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r M ρ : ℝ} {G : ClosedMatrixGroup rank}
    (P : Path G c r M ρ) (T : ℝ)
local notation "μ" => domainMeasure (ball c r)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def generator (v : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ)) : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν :=
  ClosedGroupTimeAction.action ν G (fun t => (P.node t).gauge) P.gauge_continuous.stronglyMeasurable
    (LpToLpRestrictCLM ℝ (Lp (MatrixFiber rank) 2 μ) ℝ volume 2 (Icc (0 : ℝ) T) v)

theorem generator_ae (v : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ)) :
    generator P T v =ᵐ[ν] fun t => ClosedGroupLogarithmLp.logarithm G (P.node t).gauge (v t) := by
  filter_upwards [ClosedGroupTimeAction.action_ae ν G (fun t => (P.node t).gauge)
    P.gauge_continuous.stronglyMeasurable (LpToLpRestrictCLM ℝ (Lp (MatrixFiber rank) 2 μ) ℝ volume 2 (Icc (0 : ℝ) T) v),
    LpToLpRestrictCLM_coeFn ℝ (Icc (0 : ℝ) T) v] with t ht hv
  exact ht.trans (congrArg (ClosedGroupLogarithmLp.logarithm G (P.node t).gauge) hv)

theorem quotient_weakGradient (hr : 0 < r)
    (v : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ))
    (hv : ∀ t, (P.node t).gauge.val-(P.node 0).gauge.val = ∫ u in 0..t, v u)
    {h : ℝ} (hh : 0 < h) (D : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (hD : ∀ᵐ t ∂ν, D t = RelativeGaugeDifference.derivative G (P.node (t-h)) (P.node t) h) :
    ∀ᵐ t ∂ν, WeakGradient (ball c r) (quotient P (Icc (0 : ℝ) T) v h t) (D t) := by
  filter_upwards [quotient_ae P (Icc (0 : ℝ) T) v hv hh, hD] with t ht hd
  rw [ht, hd]
  exact RelativeGaugeDifference.weakGradient G _ _ hr h

theorem exists_derivative (hr : 0 < r)
    (hρ : (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2)
    (v : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ))
    (W : Lp (Lp (CoefficientFiber rank) 2 μ) 2 (volume : Measure ℝ))
    (hv : ∀ t, (P.node t).gauge.val-(P.node 0).gauge.val = ∫ u in 0..t, v u)
    (hW : ∀ t, (P.node t).physical-(P.node 0).physical = ∫ u in 0..t, W u)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    ∃ Dseq : ℕ → Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν,
      (∀ n, ∀ᵐ t ∂ν, Dseq n t = RelativeGaugeDifference.derivative G (P.node (t-h n)) (P.node t) (h n)) ∧
      (∀ n, ‖Dseq n‖ ≤ 2*‖W‖) ∧
      ∃ D : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν,
        (∀ᵐ t ∂ν, WeakGradient (ball c r) (generator P T v t) (D t)) ∧ ‖D‖ ≤ 2*‖W‖ ∧
        ∃ f : Filter ℕ, f.NeBot ∧ f ≤ atTop ∧
          ∀ Z : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν,
            Tendsto (fun n => inner ℝ (Dseq n) Z) f (𝓝 (inner ℝ D Z)) := by
  have he (n : ℕ) := exists_quotient_derivative P (Icc (0 : ℝ) T) hr hρ W hW (hh n)
  choose Dseq hDseq hb using he
  let q := fun n => quotient P (Icc (0 : ℝ) T) v (h n)
  have hgrad (n : ℕ) : ∀ᵐ t ∂ν, WeakGradient (ball c r) (q n t) (Dseq n t) :=
    quotient_weakGradient P T hr v hv (hh n) (Dseq n) (hDseq n)
  have hbound (n : ℕ) : ‖TimeSobolevGraph.pair (ball c r) ν (q n) (Dseq n)‖ ≤ ‖v‖+2*‖W‖ := by
    have hpair : ‖TimeSobolevGraph.pair (ball c r) ν (q n) (Dseq n)‖ ≤ ‖q n‖+‖Dseq n‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      have heq := TimeSobolevGraph.norm_pair_sq (ball c r) ν (q n) (Dseq n)
      nlinarith [mul_nonneg (norm_nonneg (q n)) (norm_nonneg (Dseq n))]
    exact hpair.trans (add_le_add (norm_quotient_le P (Icc (0 : ℝ) T) v (hh n)) (hb n))
  have hqlim : Tendsto q atTop (𝓝 (generator P T v)) := tendsto_quotient P (Icc (0 : ℝ) T) v hh hlim
  obtain ⟨D, hD, _hbound, f, hf, hle, hw⟩ := TimeSobolevGraph.exists_gradient_of_weak_limit
    (ball c r) ν q Dseq (generator P T v) (Eventually.of_forall hgrad) (Eventually.of_forall hbound)
      (fun Z => hqlim.inner tendsto_const_nhds)
  letI : NeBot f := hf
  have hsharp : ‖D‖ ≤ 2*‖W‖ := WeakBanachImage.norm_le_of_weak_limit (by positivity)
    ((Eventually.of_forall hb).filter_mono hle) hw
  exact ⟨Dseq, hDseq, hb, D, hD, hsharp, f, hf, hle, hw⟩

theorem exists_four_quotients (hr : 0 < r)
    (v : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ))
    (W : Lp (Lp (CoefficientFiber rank) 2 μ) 2 (volume : Measure ℝ))
    (hv : ∀ t, (P.node t).gauge.val-(P.node 0).gauge.val = ∫ u in 0..t, v u)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (Dseq : ℕ → Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (hDseq : ∀ n, ∀ᵐ t ∂ν, Dseq n t = RelativeGaugeDifference.derivative G (P.node (t-h n)) (P.node t) (h n))
    (hb : ∀ n, ‖Dseq n‖ ≤ 2*‖W‖) :
    ∃ q₄ : ℕ → Lp (Lp (MatrixFiber rank) 4 μ) 2 ν,
      (∀ n, ∀ᵐ t ∂ν, q₄ n t =ᵐ[μ] quotient P (Icc (0 : ℝ) T) v (h n) t) ∧
      ∀ n, ‖q₄ n‖ ≤ ((SmoothBallSobolev.smoothConstant : ℝ)*(1+2/r))*(‖v‖+2*‖W‖) := by
  have he (n : ℕ) := TimeSobolevInhomogeneous.exists_four (rank := rank) c hr ν
    (quotient P (Icc (0 : ℝ) T) v (h n)) (Dseq n)
    (quotient_weakGradient P T hr v hv (hh n) (Dseq n) (hDseq n))
  choose q₄ hq₄ hb₄ using he
  refine ⟨q₄, hq₄, fun n => (hb₄ n).trans ?_⟩
  apply mul_le_mul_of_nonneg_left (add_le_add (norm_quotient_le P (Icc (0 : ℝ) T) v (hh n)) (hb n))
  exact mul_nonneg SmoothBallSobolev.smoothConstant.coe_nonneg (by positivity)

end
end YangMillsUniqueness.RelativeQuotientCompactness
