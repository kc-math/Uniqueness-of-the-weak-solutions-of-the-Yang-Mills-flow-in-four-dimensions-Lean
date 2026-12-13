import YangMillsUniqueness.Spatial.BallPoincare
import Mathlib.Topology.Order.IsLUB

/-!
# Passage from inner-ball Poincare estimates to the full ball

For actual L2 fields, the ordinary means and centered L2 energies converge
along a concentric exhaustion. The proof uses genuine monotone convergence
of Bochner set integrals and the exact Hilbert variance identity. The
full-ball estimate is then a limit of the supplied inner-ball estimates.

This is the exhaustion step only: the inner estimates for distributional
weak gradients must still be supplied by the separate smoothing argument.
No smoothness or smooth-density hypothesis occurs in the exhaustion itself.
-/

namespace YangMillsUniqueness.Spatial.BallPoincareExhaustion

noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment BallPoincare
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

private instance finite_ball (x₀ : Domain) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private theorem ball_volume_pos (x₀ : Domain) {r : ℝ} (hr : 0 < r) :
    0 < (volume.restrict (ball x₀ r)).real univ := by
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hr⟩).ne'
    measure_ball_lt_top.ne

/-- An increasing sequence of radii approaching R exhausts its open ball;
no assertion about the measure of the boundary sphere is needed. -/
theorem iUnion_ball_eq (x₀ : Domain) {R : ℝ} {r : ℕ → ℝ}
    (hrR : ∀ n, r n < R) (hrlim : Tendsto r atTop (𝓝 R)) :
    (⋃ n, ball x₀ (r n)) = ball x₀ R := by
  apply Subset.antisymm
  · exact iUnion_subset (fun n => ball_subset_ball (hrR n).le)
  · intro x hx
    have h := (tendsto_order.mp hrlim).1 (dist x x₀) (mem_ball.mp hx)
    obtain ⟨n, hn⟩ := h.exists
    exact mem_iUnion.mpr ⟨n, mem_ball.mpr hn⟩

/-- Actual Bochner integrals converge under a concentric exhaustion. -/
theorem tendsto_integral_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : Domain) {R : ℝ} {r : ℕ → ℝ} (hr : Monotone r)
    (hrR : ∀ n, r n < R) (hrlim : Tendsto r atTop (𝓝 R))
    {f : Domain → E} (hf : IntegrableOn f (ball x₀ R)) :
    Tendsto (fun n => ∫ x in ball x₀ (r n), f x) atTop
      (𝓝 (∫ x in ball x₀ R, f x)) := by
  have hu := iUnion_ball_eq x₀ hrR hrlim
  have hm : Monotone (fun n => ball x₀ (r n)) := fun n m hnm => ball_subset_ball (hr hnm)
  have hfi : IntegrableOn f (⋃ n, ball x₀ (r n)) volume := by rwa [hu]
  have ht := tendsto_setIntegral_of_monotone (μ := volume) (f := f)
    (s := fun n => ball x₀ (r n)) (fun _ => measurableSet_ball) hm hfi
  rwa [hu] at ht

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact centered-energy formula, with the actual finite-volume ordinary mean. -/
theorem centered_integral_eq (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    {q : Domain → H} (hq : MemLp q 2 (volume.restrict (ball x₀ r))) :
    (∫ x in ball x₀ r, ‖q x - mean (volume.restrict (ball x₀ r)) q‖ ^ 2) =
      (∫ x in ball x₀ r, ‖q x‖ ^ 2) -
        (volume.restrict (ball x₀ r)).real univ *
          ‖mean (volume.restrict (ball x₀ r)) q‖ ^ 2 := by
  have h := integral_sq_sub_eq (ball_volume_pos x₀ hr) hq (0 : H)
  simp only [sub_zero] at h
  linarith

omit [CompleteSpace H] in
/-- Ordinary means converge as the inner radii increase to the outer radius. -/
theorem tendsto_mean_ball (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    {r : ℕ → ℝ} (hr : Monotone r) (hrR : ∀ n, r n < R)
    (hrlim : Tendsto r atTop (𝓝 R)) {q : Domain → H}
    (hq : MemLp q 2 (volume.restrict (ball x₀ R))) :
    Tendsto (fun n => mean (volume.restrict (ball x₀ (r n))) q) atTop
      (𝓝 (mean (volume.restrict (ball x₀ R)) q)) := by
  have hvol : Tendsto (fun n => (volume.restrict (ball x₀ (r n))).real univ)
      atTop (𝓝 ((volume.restrict (ball x₀ R)).real univ)) := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      tendsto_integral_ball x₀ hr hrR hrlim
        (integrable_const (μ := volume.restrict (ball x₀ R)) (1 : ℝ))
  exact (hvol.inv₀ (ball_volume_pos x₀ hR).ne').smul
    (tendsto_integral_ball x₀ hr hrR hrlim (hq.integrable (by norm_num)))

/-- Actual centered L2 energies converge, despite the moving spatial means. -/
theorem tendsto_centered_integral_ball (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    {r : ℕ → ℝ} (hr : Monotone r) (hrpos : ∀ n, 0 < r n)
    (hrR : ∀ n, r n < R) (hrlim : Tendsto r atTop (𝓝 R)) {q : Domain → H}
    (hq : MemLp q 2 (volume.restrict (ball x₀ R))) :
    Tendsto (fun n => ∫ x in ball x₀ (r n),
      ‖q x - mean (volume.restrict (ball x₀ (r n))) q‖ ^ 2) atTop
      (𝓝 (∫ x in ball x₀ R, ‖q x - mean (volume.restrict (ball x₀ R)) q‖ ^ 2)) := by
  have hqinner (n : ℕ) : MemLp q 2 (volume.restrict (ball x₀ (r n))) :=
    hq.mono_measure (Measure.restrict_mono_set volume (ball_subset_ball (hrR n).le))
  have hvol : Tendsto (fun n => (volume.restrict (ball x₀ (r n))).real univ)
      atTop (𝓝 ((volume.restrict (ball x₀ R)).real univ)) := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      tendsto_integral_ball x₀ hr hrR hrlim
        (integrable_const (μ := volume.restrict (ball x₀ R)) (1 : ℝ))
  have hnorm := tendsto_integral_ball x₀ hr hrR hrlim
    (hq.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  have hmean := tendsto_mean_ball x₀ hR hr hrR hrlim hq
  simp only [centered_integral_eq x₀ hR hq,
    centered_integral_eq x₀ (hrpos _) (hqinner _)]
  exact hnorm.sub (hvol.mul (hmean.norm.pow 2))

/-- Inner-ball mean Poincare inequalities imply the full-ball inequality
for arbitrary L2 fields, with the sharp inherited radius factor. -/
theorem ball_poincare_of_inner_estimates {V : Type*} [NormedAddCommGroup V]
    (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    {q : Domain → H} {D : Domain → V}
    (hq : MemLp q 2 (volume.restrict (ball x₀ R)))
    (hD : MemLp D 2 (volume.restrict (ball x₀ R)))
    (hinner : ∀ r : ℝ, 0 < r → r < R →
      (∫ x in ball x₀ r, ‖q x - mean (volume.restrict (ball x₀ r)) q‖ ^ 2) ≤
        64 * r ^ 2 * ∫ x in ball x₀ r, ‖D x‖ ^ 2) :
    (∫ x in ball x₀ R, ‖q x - mean (volume.restrict (ball x₀ R)) q‖ ^ 2) ≤
      64 * R ^ 2 * ∫ x in ball x₀ R, ‖D x‖ ^ 2 := by
  obtain ⟨r, hr, hmem, hlim⟩ := exists_seq_strictMono_tendsto' hR
  have hleft := tendsto_centered_integral_ball x₀ hR hr.monotone
    (fun n => (hmem n).1) (fun n => (hmem n).2) hlim hq
  have hright := ((hlim.pow 2).const_mul 64).mul
    (tendsto_integral_ball x₀ hr.monotone (fun n => (hmem n).2) hlim
      (hD.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)))
  exact le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall (fun n => hinner (r n) (hmem n).1 (hmem n).2))

end Hilbert

/-- The same exhaustion gives the exact norm Poincare constant used by the
weak Neumann solver, for an actual mean-zero spatial L2 pair. -/
theorem meanZero_norm_le_of_inner_estimates {rank : ℕ} (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)))
    (hm : (∫ x, q x ∂domainMeasure (ball x₀ R)) = 0)
    (hinner : ∀ r : ℝ, 0 < r → r < R →
      (∫ x in ball x₀ r, ‖q x - mean (volume.restrict (ball x₀ r)) q‖ ^ 2) ≤
        64 * r ^ 2 * ∫ x in ball x₀ r, ‖D x‖ ^ 2) :
    ‖q‖ ≤ 8 * R * ‖D‖ := by
  have h := ball_poincare_of_inner_estimates x₀ hR (Lp.memLp q) (Lp.memLp D) hinner
  have hm' : mean (volume.restrict (ball x₀ R)) q = 0 := by
    simp only [mean, show (∫ x in ball x₀ R, q x) = 0 from hm, smul_zero]
  rw [hm'] at h
  simp only [sub_zero] at h
  have hnq : ‖q‖ ^ 2 = ∫ x in ball x₀ R, ‖q x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, domainMeasure]
  have hnD : ‖D‖ ^ 2 = ∫ x in ball x₀ R, ‖D x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, domainMeasure]
  rw [← hnq, ← hnD] at h
  nlinarith [norm_nonneg q, norm_nonneg D, mul_nonneg hR.le (norm_nonneg D)]

/-- Interface for the smoothing proof: a theorem on all inner balls of
actual weak pairs suffices to discharge the full weak-graph Poincare input.
The only supplied estimates concern strictly smaller balls. -/
theorem meanZeroPoincare_of_inner_estimates {rank : ℕ} (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    (hinner : ∀ (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
      (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R))),
      WeakGradient (ball x₀ R) q D → ∀ r : ℝ, 0 < r → r < R →
      (∫ x in ball x₀ r, ‖q x - mean (volume.restrict (ball x₀ r)) q‖ ^ 2) ≤
        64 * r ^ 2 * ∫ x in ball x₀ r, ‖D x‖ ^ 2) :
    WeakSobolevNeumann.MeanZeroPoincare (rank := rank) (ball x₀ R) (8 * R) := by
  intro q D hweak hm
  exact meanZero_norm_le_of_inner_estimates x₀ hR q D hm (hinner q D hweak)

end
end YangMillsUniqueness.Spatial.BallPoincareExhaustion
