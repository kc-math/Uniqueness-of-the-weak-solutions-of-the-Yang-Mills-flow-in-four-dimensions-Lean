import YangMillsUniqueness.Spatial.LpMollification
import YangMillsUniqueness.Spatial.SmoothWeakGradient
import YangMillsUniqueness.Spatial.BallPoincareExhaustion

/-!
# Inner-ball Poincare for actual weak Sobolev fields

The original fields are extended by zero only as L2 functions. Their weak
gradient identity is retained on the original ball, never asserted across
the boundary. Smoothing with kernels supported inside that ball gives
actual smooth fields on each strictly smaller concentric ball. Strong L2
convergence and the proved smooth Poincare estimate then give the genuine
weak inner-ball estimate. The proved concentric-ball exhaustion then
completes ordinary-mean Poincare on the full ball.
-/

namespace YangMillsUniqueness.Spatial.WeakBallPoincare

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance ballFinite (x₀ : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ r)) := ⟨by
  change volume.restrict (ball x₀ r) univ < (⊤ : ℝ≥0∞)
  rw [Measure.restrict_apply_univ]
  exact isBounded_ball.measure_lt_top⟩

local instance ballFiniteRaw (x₀ : Domain) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (ball x₀ r)) := ⟨by
  rw [Measure.restrict_apply_univ]
  exact isBounded_ball.measure_lt_top⟩

variable {rank : ℕ}

/-- A reflected bump centered at an inner point has support within the
outer ball if its radius is less than the margin between the balls. -/
theorem reflected_bump_support {x₀ x : Domain} {r R : ℝ}
    (hx : x ∈ ball x₀ r) (φ : ContDiffBump (0 : Domain)) (hφ : φ.rOut < R - r) :
    tsupport (fun y => φ.normed volume (x - y)) ⊆ ball x₀ R := by
  have hsub : tsupport (fun y => φ.normed volume (x - y)) ⊆ closedBall x φ.rOut := by
    apply closure_minimal ?_ isClosed_closedBall
    intro y hy
    have hk : x - y ∈ tsupport (φ.normed volume) := subset_tsupport _ hy
    rw [φ.tsupport_normed_eq] at hk
    have hn : ‖x - y‖ ≤ φ.rOut := by simpa using hk
    simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev y x] using hn
  intro y hy
  have hdist := mem_closedBall.mp (hsub hy)
  have hx' := mem_ball.mp hx
  apply mem_ball.mpr
  have htri := dist_triangle y x x₀
  linarith

/-- Restriction to a ball followed by subtraction of its ordinary mean
is a constructed continuous linear map on global L2. -/
def centerOn (x₀ : Domain) (r : ℝ) :
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ]
      Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ r)) :=
  LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball x₀ r) -
    (Lp.constL 2 (domainMeasure (ball x₀ r)) ℝ).comp
      (((domainMeasure (ball x₀ r)).real univ)⁻¹ •
        LpMollification.setIntegralL (ball x₀ r) measurableSet_ball isBounded_ball.measure_lt_top.ne)

theorem centerOn_ae (x₀ : Domain) (r : ℝ)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    centerOn x₀ r q =ᵐ[domainMeasure (ball x₀ r)]
      fun x => q x - mean (domainMeasure (ball x₀ r)) q := by
  have he := Lp.coeFn_sub
    (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball x₀ r) q)
    (Lp.const 2 (volume.restrict (ball x₀ r))
      (mean (domainMeasure (ball x₀ r)) q))
  have hform : centerOn x₀ r q =
      LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball x₀ r) q -
        Lp.const 2 (volume.restrict (ball x₀ r)) (mean (domainMeasure (ball x₀ r)) q) := by
    unfold centerOn
    change LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball x₀ r) q -
      (Lp.constL 2 (volume.restrict (ball x₀ r)) ℝ)
        ((((volume.restrict (ball x₀ r)).real univ)⁻¹ •
          LpMollification.setIntegralL (ball x₀ r) measurableSet_ball
            isBounded_ball.measure_lt_top.ne) q) = _
    simp only [_root_.smul_apply, Lp.constL_apply, LpMollification.setIntegralL_apply,
      mean, domainMeasure]
  rw [hform]
  filter_upwards [he, LpToLpRestrictCLM_coeFn ℝ (ball x₀ r) q,
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := volume.restrict (ball x₀ r))
      (c := mean (domainMeasure (ball x₀ r)) q)] with x hs hq hc
  simp only [hs, Pi.sub_apply, hq, hc, Function.const_apply]

private theorem norm_sq_of_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Domain} (q : Lp V 2 μ) {f : Domain → V} (hf : q =ᵐ[μ] f) :
    ‖q‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]

theorem centerOn_norm_sq (x₀ : Domain) (r : ℝ)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    ‖centerOn x₀ r q‖ ^ 2 =
      ∫ x in ball x₀ r, ‖q x - mean (domainMeasure (ball x₀ r)) q‖ ^ 2 :=
  norm_sq_of_ae _ (centerOn_ae x₀ r q)

/-- The smooth Poincare theorem expressed entirely through actual L2
classes and the continuous mean-subtraction map. -/
theorem smooth_representative_bound (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f)
    (hq : q =ᵐ[domainMeasure (ball x₀ r)] f)
    (hD : D =ᵐ[domainMeasure (ball x₀ r)] coordinateGradient f) :
    ‖centerOn x₀ r q‖ ^ 2 ≤ 64 * r ^ 2 *
      ‖LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (ball x₀ r) D‖ ^ 2 := by
  rw [centerOn_norm_sq, norm_sq_of_ae _
    ((LpToLpRestrictCLM_coeFn ℝ (ball x₀ r) D).trans hD)]
  have hm : mean (domainMeasure (ball x₀ r)) q = mean (domainMeasure (ball x₀ r)) f := by
    unfold mean
    rw [integral_congr_ae hq]
  have hv : (∫ x in ball x₀ r, ‖q x - mean (domainMeasure (ball x₀ r)) q‖ ^ 2) =
      ∫ x in ball x₀ r, ‖f x - mean (domainMeasure (ball x₀ r)) f‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hq] with x hx
    rw [hx, hm]
  rw [hv]
  exact matrix_ball_poincare x₀ hr hf

/-- For each inner point, the average of the zero-extended gradient
represents the genuine derivative of the averaged field. Only the weak
identity inside the outer ball is used. -/
theorem average_gradient_ae_inner (x₀ : Domain) {r R : ℝ}
    (φ : ContDiffBump (0 : Domain)) (hφ : φ.rOut < R - r)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient (ball x₀ R) q D) :
    LpMollification.average φ D =ᵐ[domainMeasure (ball x₀ r)]
      coordinateGradient (WeakDerivativeConvolution.smooth (φ.normed volume) q) := by
  filter_upwards [self_mem_ae_restrict measurableSet_ball,
    ae_restrict_of_ae (LpMollification.average_ae_pointwise φ D)] with x hx hDx
  rw [hDx]
  apply PiLp.ext
  intro i
  rw [SmoothWeakGradient.coordinateGradient_apply,
    WeakDerivativeConvolution.fderiv_smooth_coordinate_on φ.contDiff_normed
      φ.hasCompactSupport_normed ((Lp.memLp q).locallyIntegrable (by norm_num)) hweak x
      (reflected_bump_support hx φ hφ), convolution_eq_swap]
  have hi : Integrable (fun y => φ.normed volume (x - y) • D y) volume :=
    φ.hasCompactSupport_normed.convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
      ((Lp.memLp D).locallyIntegrable (by norm_num)) φ.continuous_normed x
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).integral_comp_comm hi).symm

/-- Shrinking bumps whose radii are all smaller than the prescribed margin. -/
def interiorBump (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0 : Domain) where
  rIn := (δ * (1 / ((n : ℝ) + 1))) / 2
  rOut := δ * (1 / ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem interiorBump_radius_le (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    (interiorBump δ hδ n).rOut ≤ δ := by
  change δ * (1 / ((n : ℝ) + 1)) ≤ δ
  have hh : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hδ.le

theorem interiorBump_radius_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (interiorBump δ hδ n).rOut) atTop (𝓝 0) := by
  unfold interiorBump
  simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ

/-- An actual L2 pair that obeys the weak derivative equation only in the
outer ball satisfies Poincare on every strictly smaller concentric ball.
The L2 approximations used in this proof are constructed mollifications. -/
theorem inner_bound_global_representatives (x₀ : Domain) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient (ball x₀ R) q D) :
    (∫ x in ball x₀ r, ‖q x - mean (domainMeasure (ball x₀ r)) q‖ ^ 2) ≤
      64 * r ^ 2 * ∫ x in ball x₀ r, ‖D x‖ ^ 2 := by
  let δ : ℝ := (R - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let φ : ℕ → ContDiffBump (0 : Domain) := interiorBump δ hδ
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    interiorBump_radius_tendsto δ hδ
  have hmarg (n : ℕ) : (φ n).rOut < R - r :=
    (interiorBump_radius_le δ hδ n).trans_lt (by dsimp [δ]; linarith)
  have hbound (n : ℕ) :
      ‖centerOn x₀ r (LpMollification.average (φ n) q)‖ ^ 2 ≤ 64 * r ^ 2 *
        ‖LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (ball x₀ r)
          (LpMollification.average (φ n) D)‖ ^ 2 := by
    apply smooth_representative_bound x₀ hr
      (LpMollification.average (φ n) q) (LpMollification.average (φ n) D)
      (f := WeakDerivativeConvolution.smooth ((φ n).normed volume) q)
      ((WeakDerivativeConvolution.contDiff_smooth (φ n).contDiff_normed
        (φ n).hasCompactSupport_normed ((Lp.memLp q).locallyIntegrable (by norm_num))).of_le
          (by simp))
    · rw [WeakDerivativeConvolution.smooth_eq_convolution]
      exact ae_restrict_of_ae (LpMollification.average_ae_pointwise (φ n) q)
    · exact average_gradient_ae_inner x₀ (φ n) (hmarg n) q D hweak
  have hqconv := ((centerOn (rank := rank) x₀ r).continuous.tendsto q).comp
    (LpMollification.average_tendsto hφ q)
  have hDconv := ((LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2
    (ball x₀ r)).continuous.tendsto D).comp (LpMollification.average_tendsto hφ D)
  have hlim := le_of_tendsto_of_tendsto (hqconv.norm.pow 2)
    ((hDconv.norm.pow 2).const_mul (64 * r ^ 2)) (Eventually.of_forall hbound)
  rw [centerOn_norm_sq, norm_sq_of_ae _ (LpToLpRestrictCLM_coeFn ℝ (ball x₀ r) D)] at hlim
  exact hlim

/-- The genuine inner-ball inequality for arbitrary raw L2 weak Sobolev
fields on the outer ball. The proof constructs zero extensions solely as
L2 classes and retains the original weak equation only inside that ball. -/
theorem inner_ball_poincare (x₀ : Domain) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure (ball x₀ R)))
    (hD : MemLp D 2 (domainMeasure (ball x₀ R)))
    (hweak : WeakGradient (ball x₀ R) q D) :
    (∫ x in ball x₀ r, ‖q x - mean (domainMeasure (ball x₀ r)) q‖ ^ 2) ≤
      64 * r ^ 2 * ∫ x in ball x₀ r, ‖D x‖ ^ 2 := by
  have hqext : MemLp ((ball x₀ R).indicator q) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hq
  have hDext : MemLp ((ball x₀ R).indicator D) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hD
  let qg : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
    hqext.toLp ((ball x₀ R).indicator q)
  let Dg : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
    hDext.toLp ((ball x₀ R).indicator D)
  have hqg : qg =ᵐ[domainMeasure (ball x₀ R)] q := by
    filter_upwards [ae_restrict_of_ae hqext.coeFn_toLp,
      self_mem_ae_restrict measurableSet_ball] with x hx hxB
    exact hx.trans (Set.indicator_of_mem hxB q)
  have hDg : Dg =ᵐ[domainMeasure (ball x₀ R)] D := by
    filter_upwards [ae_restrict_of_ae hDext.coeFn_toLp,
      self_mem_ae_restrict measurableSet_ball] with x hx hxB
    exact hx.trans (Set.indicator_of_mem hxB D)
  have hwg : WeakGradient (ball x₀ R) qg Dg :=
    SmoothWeakGradient.weakGradient_congr hweak hqg.symm hDg.symm
  have h := inner_bound_global_representatives x₀ hr hrR qg Dg hwg
  have hqinner : qg =ᵐ[domainMeasure (ball x₀ r)] q :=
    ae_mono (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl) hqg
  have hDinner : Dg =ᵐ[domainMeasure (ball x₀ r)] D :=
    ae_mono (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl) hDg
  have hm : mean (domainMeasure (ball x₀ r)) qg = mean (domainMeasure (ball x₀ r)) q := by
    unfold mean
    rw [integral_congr_ae hqinner]
  have hleft : (∫ x in ball x₀ r, ‖qg x - mean (domainMeasure (ball x₀ r)) qg‖ ^ 2) =
      ∫ x in ball x₀ r, ‖q x - mean (domainMeasure (ball x₀ r)) q‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hqinner] with x hx
    rw [hx, hm]
  have hright : (∫ x in ball x₀ r, ‖Dg x‖ ^ 2) = ∫ x in ball x₀ r, ‖D x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hDinner] with x hx
    rw [hx]
  rwa [hleft, hright] at h

/-- Ordinary-mean Poincare on the full actual four-ball, proved for every
L2 field with the actual distributional L2 gradient. No domain Poincare
estimate, density premise, or extension operator is supplied. -/
theorem weak_ball_poincare (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure (ball x₀ R)))
    (hD : MemLp D 2 (domainMeasure (ball x₀ R)))
    (hweak : WeakGradient (ball x₀ R) q D) :
    (∫ x in ball x₀ R, ‖q x - mean (domainMeasure (ball x₀ R)) q‖ ^ 2) ≤
      64 * R ^ 2 * ∫ x in ball x₀ R, ‖D x‖ ^ 2 :=
  BallPoincareExhaustion.ball_poincare_of_inner_estimates x₀ hR hq hD
    (fun _ hr hrR => inner_ball_poincare x₀ hr hrR hq hD hweak)

/-- The ordinary L2 Poincare input of the concrete weak Neumann solver is
now discharged on every positive-radius Euclidean four-ball. The critical
L4 domain inequality remains separate. -/
theorem meanZeroPoincare_ball (x₀ : Domain) {R : ℝ} (hR : 0 < R) :
    WeakSobolevNeumann.MeanZeroPoincare (rank := rank) (ball x₀ R) (8 * R) := by
  apply BallPoincareExhaustion.meanZeroPoincare_of_inner_estimates x₀ hR
  intro q D hweak r hr hrR
  exact inner_ball_poincare x₀ hr hrR (Lp.memLp q) (Lp.memLp D) hweak

end
end YangMillsUniqueness.Spatial.WeakBallPoincare
