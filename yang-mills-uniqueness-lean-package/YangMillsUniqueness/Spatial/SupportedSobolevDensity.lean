import YangMillsUniqueness.Spatial.ZeroTraceExtension
import YangMillsUniqueness.Spatial.MollifiedCompactness

/-!
# Interior smooth approximation of supported global Sobolev fields

A positive dilation contracts the support strictly inside the ball.
Mollification is then chosen below the remaining margin, separately for
each dilation. Both values and actual weak derivatives converge in L2.
-/

namespace YangMillsUniqueness.Spatial.SupportedSobolevDensity

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare LpDilation WeakGradientDilation
open scoped Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem global_weakGradient_dilateLp (c : Domain) {t : ℝ} (ht : 0 < t)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hw : WeakGradient univ q D) :
    WeakGradient univ (dilateLp c t ht q)
      (t • dilateLp c t ht D : Lp (CoefficientFiber rank) 2 volume) := by
  have h := weakGradient_dilate_preimage hw c ht
  simp only [preimage_univ] at h
  apply SmoothWeakGradient.weakGradient_congr h
  · simpa only [domainMeasure, Measure.restrict_univ] using (dilateLp_ae c t ht q).symm
  · simp only [domainMeasure, Measure.restrict_univ]
    filter_upwards [dilateLp_ae c t ht D, Lp.coeFn_smul t (dilateLp c t ht D)] with x hx hs
    simp only [hs, Pi.smul_apply, hx, Function.comp_apply]

/-- The support radius is divided by the positive dilation factor. -/
theorem dilateLp_supported {V : Type*} [NormedAddCommGroup V] (c : Domain) (R : ℝ)
    {t : ℝ} (ht : 0 < t) (q : Lp V 2 (volume : Measure Domain))
    (hs : ∀ᵐ x ∂volume, x ∉ closedBall c R → q x = 0) :
    ∀ᵐ x ∂volume, x ∉ closedBall c (R / t) → dilateLp c t ht q x = 0 := by
  filter_upwards [dilateLp_ae c t ht q, (quasiMeasurePreserving_dilate c ht).ae hs] with x hx hq
  intro hnx
  rw [hx]
  apply hq
  intro hm
  apply hnx
  simp only [mem_closedBall, dist_eq_norm, dilate, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at hm ⊢
  exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hm)

/-- For a supported global pair and a fixed outer margin, construct a
compact smooth field with support strictly inside the outer ball and
arbitrarily small simultaneous value and derivative errors. -/
theorem exists_smooth_with_margin (c : Domain) {R r ε : ℝ}
    (hRr : R < r) (hε : 0 < ε)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hw : WeakGradient univ q D)
    (hs : ∀ᵐ x ∂volume, x ∉ closedBall c R → q x = 0) :
    ∃ (f : Domain → MatrixFiber rank)
      (v : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
      (G : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)),
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball c r ∧
      v =ᵐ[volume] f ∧ G =ᵐ[volume] coordinateGradient f ∧ dist v q < ε ∧ dist G D < ε := by
  let δ := (r - R) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hRr)
  let φ : ℕ → ContDiffBump (0 : Domain) := WeakBallPoincare.interiorBump δ hδ
  have hφ := WeakBallPoincare.interiorBump_radius_tendsto δ hδ
  have hv := LpMollification.average_tendsto hφ q
  have hG := LpMollification.average_tendsto hφ D
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.mp hv ε hε).and
    (Metric.tendsto_nhds.mp hG ε hε)).exists
  let f := WeakDerivativeConvolution.smooth ((φ n).normed volume) q
  have hsmall : R + (φ n).rOut < r := by
    have hle := WeakBallPoincare.interiorBump_radius_le δ hδ n
    dsimp only [δ] at hle
    linarith
  have hsup : tsupport f ⊆ closedBall c (R + (φ n).rOut) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hnmem
    exact hx (MollifiedCompactness.smooth_eq_zero_outside (φ n) q c R hs hnmem)
  have hcompact : HasCompactSupport f :=
    (isCompact_closedBall c (R + (φ n).rOut)).of_isClosed_subset (isClosed_tsupport f) hsup
  refine ⟨f, LpMollification.average (φ n) q, LpMollification.average (φ n) D,
    WeakDerivativeConvolution.contDiff_smooth (φ n).contDiff_normed (φ n).hasCompactSupport_normed
      ((Lp.memLp q).locallyIntegrable (by norm_num)), hcompact,
    hsup.trans (closedBall_subset_ball hsmall), MollifiedCompactness.average_ae_smooth (φ n) q,
    ?_, hn, hn'⟩
  filter_upwards [LpMollification.average_gradient_ae (φ n) q D hw] with x hx
  rw [hx]
  apply PiLp.ext
  intro i
  rw [SmoothWeakGradient.coordinateGradient_apply]

/-- Every supported global weak Sobolev pair is the strong graph limit
of actual compact C-infinity fields supported strictly inside the ball. -/
theorem exists_compact_smooth_approximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hw : WeakGradient univ q D)
    (hs : ∀ᵐ x ∂volume, x ∉ closedBall c r → q x = 0) :
    ∃ (f : ℕ → Domain → MatrixFiber rank)
      (v : ℕ → Lp (MatrixFiber rank) 2 (volume : Measure Domain))
      (G : ℕ → Lp (CoefficientFiber rank) 2 (volume : Measure Domain)),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧ (∀ n, HasCompactSupport (f n)) ∧
      (∀ n, tsupport (f n) ⊆ ball c r) ∧
      (∀ n, v n =ᵐ[volume] f n) ∧ (∀ n, G n =ᵐ[volume] coordinateGradient (f n)) ∧
      Tendsto v atTop (𝓝 q) ∧ Tendsto G atTop (𝓝 D) := by
  let t : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have ht₁ (n : ℕ) : 1 < t n := lt_add_of_pos_right 1 (by positivity)
  have htlim : Tendsto t atTop (𝓝 1) := by
    simpa only [t, Pi.add_def, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
  let qₙ := fun n => dilateLp c (t n) (ht n) q
  let Dₙ := fun n => t n • dilateLp c (t n) (ht n) D
  have hqₙ : Tendsto qₙ atTop (𝓝 q) := dilateLp_tendsto c ht htlim q
  have hDₙ : Tendsto Dₙ atTop (𝓝 D) := by
    simpa only [one_smul] using htlim.smul (dilateLp_tendsto c ht htlim D)
  have hnear (n : ℕ) := exists_smooth_with_margin c (div_lt_self hr (ht₁ n))
    (ε := 1 / ((n : ℝ) + 1)) (by positivity) (qₙ n) (Dₙ n)
    (global_weakGradient_dilateLp c (ht n) q D hw) (dilateLp_supported c r (ht n) q hs)
  choose f v G hf hcompact hsupport hv hG hvnear hGnear using hnear
  refine ⟨f, v, G, hf, hcompact, hsupport, hv, hG, ?_, ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
    · intro n
      exact (dist_triangle (v n) (qₙ n) q).trans (add_le_add_left (hvnear n).le _)
    · simpa only [zero_add] using tendsto_one_div_add_atTop_nhds_zero_nat.add
        (tendsto_iff_dist_tendsto_zero.mp hqₙ)
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
    · intro n
      exact (dist_triangle (G n) (Dₙ n) D).trans (add_le_add_left (hGnear n).le _)
    · simpa only [zero_add] using tendsto_one_div_add_atTop_nhds_zero_nat.add
        (tendsto_iff_dist_tendsto_zero.mp hDₙ)

end
end YangMillsUniqueness.Spatial.SupportedSobolevDensity
