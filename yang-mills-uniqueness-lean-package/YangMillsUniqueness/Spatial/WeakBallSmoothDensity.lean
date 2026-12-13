import YangMillsUniqueness.Spatial.WeakBallPoincare
import YangMillsUniqueness.Spatial.CriticalPoincareBridge
import YangMillsUniqueness.Spatial.WeakGradientDilation

/-!
# Smooth density for the actual weak Sobolev graph on a ball

Restriction and zero extension here are operations on L2 classes. The
weak derivative is transported to a larger ball before convolution.
Mollification then gives strong value and derivative approximation on
the original ball, including points arbitrarily close to its boundary.
-/

namespace YangMillsUniqueness.Spatial.WeakBallSmoothDensity

noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment WeakBallPoincare BallPoincare WeakSobolevClosed
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance finite_ball (c : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable {rank : ℕ}

private abbrev GlobalL2 (V : Type*) [NormedAddCommGroup V] :=
  Lp V 2 (volume : Measure Domain)

private abbrev BallL2 (V : Type*) [NormedAddCommGroup V] (c : Domain) (r : ℝ) :=
  Lp V 2 (domainMeasure (ball c r))

/-- Restrict an actual L2 class to the ball. -/
private abbrev restrictOn (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Domain) (r : ℝ) : GlobalL2 V →L[ℝ] BallL2 V c r :=
  LpToLpRestrictCLM Domain V ℝ volume 2 (ball c r)

private theorem restrictOn_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Domain) (r : ℝ) (q : GlobalL2 V) :
    restrictOn V c r q =ᵐ[domainMeasure (ball c r)] q :=
  LpToLpRestrictCLM_coeFn ℝ (ball c r) q

private theorem memLp_zeroExtension {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) (q : BallL2 V c r) :
    MemLp ((ball c r).indicator q) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp q)

/-- Extend the value of an L2 class by zero. This does not extend its weak
derivative across the boundary. -/
def zeroExtension {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) (q : BallL2 V c r) : GlobalL2 V :=
  (memLp_zeroExtension c r q).toLp ((ball c r).indicator q)

theorem zeroExtension_ae_ball {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) (q : BallL2 V c r) :
    zeroExtension c r q =ᵐ[domainMeasure (ball c r)] q := by
  filter_upwards [ae_restrict_of_ae (memLp_zeroExtension c r q).coeFn_toLp,
    self_mem_ae_restrict measurableSet_ball] with x hx hxB
  exact hx.trans (indicator_of_mem hxB q)

private theorem restrictOn_zeroExtension {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Domain) (r : ℝ) (q : BallL2 V c r) :
    restrictOn V c r (zeroExtension c r q) = q :=
  Lp.ext ((restrictOn_ae c r _).trans (zeroExtension_ae_ball c r q))

/-- If the weak derivative identity holds on a strictly larger ball,
actual mollification approximates both L2 components on the inner ball
to any prescribed tolerance. -/
theorem exists_smooth_near_restriction (c : Domain) {r R ε : ℝ}
    (hrR : r < R) (hε : 0 < ε)
    (q : GlobalL2 (MatrixFiber rank)) (D : GlobalL2 (CoefficientFiber rank))
    (hweak : WeakGradient (ball c R) q D) :
    ∃ (f : Domain → MatrixFiber rank) (v : BallL2 (MatrixFiber rank) c r)
      (G : BallL2 (CoefficientFiber rank) c r),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      v =ᵐ[domainMeasure (ball c r)] f ∧
      G =ᵐ[domainMeasure (ball c r)] coordinateGradient f ∧
      dist v (restrictOn _ c r q) < ε ∧ dist G (restrictOn _ c r D) < ε := by
  let δ := (R - r) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hrR)
  let φ : ℕ → ContDiffBump (0 : Domain) := interiorBump δ hδ
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    interiorBump_radius_tendsto δ hδ
  have hmargin (n : ℕ) : (φ n).rOut < R - r :=
    (interiorBump_radius_le δ hδ n).trans_lt (half_lt_self (sub_pos.mpr hrR))
  let vₙ := fun n => restrictOn (MatrixFiber rank) c r (LpMollification.average (φ n) q)
  let Gₙ := fun n => restrictOn (CoefficientFiber rank) c r (LpMollification.average (φ n) D)
  have hv : Tendsto vₙ atTop (𝓝 (restrictOn _ c r q)) :=
    ((restrictOn (MatrixFiber rank) c r).continuous.tendsto q).comp
      (LpMollification.average_tendsto hφ q)
  have hG : Tendsto Gₙ atTop (𝓝 (restrictOn _ c r D)) :=
    ((restrictOn (CoefficientFiber rank) c r).continuous.tendsto D).comp
      (LpMollification.average_tendsto hφ D)
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.mp hv ε hε).and
    (Metric.tendsto_nhds.mp hG ε hε)).exists
  let f := WeakDerivativeConvolution.smooth ((φ n).normed volume) q
  refine ⟨f, vₙ n, Gₙ n, ?_, ?_, ?_, hn, hn'⟩
  · exact WeakDerivativeConvolution.contDiff_smooth (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed ((Lp.memLp q).locallyIntegrable (by norm_num))
  · have he : LpMollification.average (φ n) q =ᵐ[volume] f := by
      dsimp only [f]
      rw [WeakDerivativeConvolution.smooth_eq_convolution]
      exact LpMollification.average_ae_pointwise (φ n) q
    exact (restrictOn_ae c r _).trans (ae_restrict_of_ae he)
  · exact (restrictOn_ae c r _).trans (average_gradient_ae_inner c (φ n) (hmargin n) q D hweak)

/-- Choose mollification errors tending to zero for a sequence of weak
pairs defined on larger balls. The margin may shrink with the sequence. -/
theorem exists_smooth_approximation_of_outer_pairs (c : Domain) (r : ℝ)
    (R : ℕ → ℝ) (hrR : ∀ n, r < R n)
    (qₙ : ℕ → GlobalL2 (MatrixFiber rank)) (Dₙ : ℕ → GlobalL2 (CoefficientFiber rank))
    (hweak : ∀ n, WeakGradient (ball c (R n)) (qₙ n) (Dₙ n))
    (q : GlobalL2 (MatrixFiber rank)) (D : GlobalL2 (CoefficientFiber rank))
    (hq : Tendsto qₙ atTop (𝓝 q)) (hD : Tendsto Dₙ atTop (𝓝 D)) :
    ∃ (f : ℕ → Domain → MatrixFiber rank) (v : ℕ → BallL2 (MatrixFiber rank) c r)
      (G : ℕ → BallL2 (CoefficientFiber rank) c r),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ n, v n =ᵐ[domainMeasure (ball c r)] f n) ∧
      (∀ n, G n =ᵐ[domainMeasure (ball c r)] coordinateGradient (f n)) ∧
      Tendsto v atTop (𝓝 (restrictOn _ c r q)) ∧ Tendsto G atTop (𝓝 (restrictOn _ c r D)) := by
  have hnear (n : ℕ) := exists_smooth_near_restriction c (hrR n)
    (ε := 1 / ((n : ℝ) + 1)) (by positivity) (qₙ n) (Dₙ n) (hweak n)
  choose f v G hf hv hG hvnear hGnear using hnear
  have hvlim : Tendsto (fun n => restrictOn (MatrixFiber rank) c r (qₙ n)) atTop
      (𝓝 (restrictOn _ c r q)) :=
    ((restrictOn (MatrixFiber rank) c r).continuous.tendsto q).comp hq
  have hGlim : Tendsto (fun n => restrictOn (CoefficientFiber rank) c r (Dₙ n)) atTop
      (𝓝 (restrictOn _ c r D)) :=
    ((restrictOn (CoefficientFiber rank) c r).continuous.tendsto D).comp hD
  refine ⟨f, v, G, hf, hv, hG, ?_, ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
    · intro n
      exact (dist_triangle (v n) (restrictOn _ c r (qₙ n)) _).trans
        (add_le_add_left (hvnear n).le _)
    · simpa only [zero_add] using tendsto_one_div_add_atTop_nhds_zero_nat.add
        (tendsto_iff_dist_tendsto_zero.mp hvlim)
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
    · intro n
      exact (dist_triangle (G n) (restrictOn _ c r (Dₙ n)) _).trans
        (add_le_add_left (hGnear n).le _)
    · simpa only [zero_add] using tendsto_one_div_add_atTop_nhds_zero_nat.add
        (tendsto_iff_dist_tendsto_zero.mp hGlim)

private def meanCLM (c : Domain) (r : ℝ) :
    BallL2 (MatrixFiber rank) c r →L[ℝ] MatrixFiber rank :=
  ((domainMeasure (ball c r)).real univ)⁻¹ •
    scalarTest (ball c r) (fun _ => (1 : ℝ)) (memLp_const 1)

private theorem meanCLM_apply (c : Domain) (r : ℝ)
    (v : BallL2 (MatrixFiber rank) c r) :
    meanCLM c r v = spatialMean (ball c r) v := by
  simp only [meanCLM, smul_apply, scalarTest_apply, one_smul, spatialMean]

private def centerLocal (c : Domain) (r : ℝ) :
    BallL2 (MatrixFiber rank) c r →L[ℝ] BallL2 (MatrixFiber rank) c r :=
  ContinuousLinearMap.id ℝ _ -
    (Lp.constL 2 (domainMeasure (ball c r)) ℝ).comp (meanCLM c r)

private theorem centerLocal_ae (c : Domain) (r : ℝ)
    (v : BallL2 (MatrixFiber rank) c r) :
    centerLocal c r v =ᵐ[domainMeasure (ball c r)] fun x => v x - spatialMean (ball c r) v := by
  have he : centerLocal c r v =
      v - Lp.const 2 (domainMeasure (ball c r)) (spatialMean (ball c r) v) := by
    simp only [centerLocal, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, meanCLM_apply, Lp.constL_apply]
  rw [he]
  filter_upwards [Lp.coeFn_sub v (Lp.const 2 (domainMeasure (ball c r)) (spatialMean (ball c r) v)),
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := domainMeasure (ball c r))
      (c := spatialMean (ball c r) v)] with x hx hconst
  simp only [hx, Pi.sub_apply, hconst, Function.const_apply]

private theorem centerLocal_integral_eq_zero (c : Domain) (r : ℝ)
    (v : BallL2 (MatrixFiber rank) c r) :
    (∫ x, centerLocal c r v x ∂domainMeasure (ball c r)) = 0 :=
  (integral_congr_ae (centerLocal_ae c r v)).trans
    (CriticalPoincareBridge.integral_sub_spatialMean (ball c r) v)

private theorem centerLocal_eq_of_integral_eq_zero (c : Domain) (r : ℝ)
    (v : BallL2 (MatrixFiber rank) c r)
    (hv : (∫ x, v x ∂domainMeasure (ball c r)) = 0) :
    centerLocal c r v = v := by
  apply Lp.ext
  simpa only [spatialMean, hv, smul_zero, sub_zero] using centerLocal_ae c r v

private theorem coordinateGradient_sub_const (f : Domain → MatrixFiber rank)
    (a : MatrixFiber rank) (x : Domain) :
    coordinateGradient (fun y => f y - a) x = coordinateGradient f x := by
  apply PiLp.ext
  intro i
  rw [SmoothWeakGradient.coordinateGradient_apply, SmoothWeakGradient.coordinateGradient_apply,
    fderiv_sub_const]

/-- Center smooth approximants without changing any of their gradients. -/
private theorem center_smooth_approximants (c : Domain) (r : ℝ)
    (q : BallL2 (MatrixFiber rank) c r)
    (hq : (∫ x, q x ∂domainMeasure (ball c r)) = 0)
    (f : ℕ → Domain → MatrixFiber rank) (v : ℕ → BallL2 (MatrixFiber rank) c r)
    (G : ℕ → BallL2 (CoefficientFiber rank) c r)
    (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hv : ∀ n, v n =ᵐ[domainMeasure (ball c r)] f n)
    (hG : ∀ n, G n =ᵐ[domainMeasure (ball c r)] coordinateGradient (f n))
    (hlim : Tendsto v atTop (𝓝 q)) :
    ∃ (g : ℕ → Domain → MatrixFiber rank) (w : ℕ → BallL2 (MatrixFiber rank) c r),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧
      (∀ n, w n =ᵐ[domainMeasure (ball c r)] g n) ∧
      (∀ n, G n =ᵐ[domainMeasure (ball c r)] coordinateGradient (g n)) ∧
      (∀ n, (∫ x, w n x ∂domainMeasure (ball c r)) = 0) ∧ Tendsto w atTop (𝓝 q) := by
  let g := fun n x => f n x - spatialMean (ball c r) (v n)
  let w := fun n => centerLocal c r (v n)
  refine ⟨g, w, fun n => (hf n).sub contDiff_const, ?_, ?_,
    fun n => centerLocal_integral_eq_zero c r (v n), ?_⟩
  · intro n
    filter_upwards [centerLocal_ae c r (v n), hv n] with x hx hy
    exact hx.trans (congrArg (fun u => u - spatialMean (ball c r) (v n)) hy)
  · intro n
    refine (hG n).trans (Eventually.of_forall (fun x => ?_))
    exact (coordinateGradient_sub_const (f n) (spatialMean (ball c r) (v n)) x).symm
  · have h := ((centerLocal c r).continuous.tendsto q).comp hlim
    rw [centerLocal_eq_of_integral_eq_zero c r q hq] at h
    exact h

open LpDilation WeakGradientDilation

/-- Every actual L2 weak Sobolev pair on a positive-radius four-ball is
a strong L2 value and gradient limit of globally smooth matrix fields.
The dilation creates a margin for each mollification. -/
theorem exists_smooth_approximation_ball (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : BallL2 (MatrixFiber rank) c r) (D : BallL2 (CoefficientFiber rank) c r)
    (hweak : WeakGradient (ball c r) q D) :
    ∃ (f : ℕ → Domain → MatrixFiber rank) (v : ℕ → BallL2 (MatrixFiber rank) c r)
      (G : ℕ → BallL2 (CoefficientFiber rank) c r),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ n, v n =ᵐ[domainMeasure (ball c r)] f n) ∧
      (∀ n, G n =ᵐ[domainMeasure (ball c r)] coordinateGradient (f n)) ∧
      Tendsto v atTop (𝓝 q) ∧ Tendsto G atTop (𝓝 D) := by
  obtain ⟨t, _, htmem, htlim⟩ := exists_seq_strictMono_tendsto' (show (1 / 2 : ℝ) < 1 by norm_num)
  have ht (n : ℕ) : 0 < t n := (by norm_num : (0 : ℝ) < 1 / 2).trans (htmem n).1
  let qg := zeroExtension c r q
  let Dg := zeroExtension c r D
  have hweakg : WeakGradient (ball c r) qg Dg :=
    SmoothWeakGradient.weakGradient_congr hweak
      (zeroExtension_ae_ball c r q).symm (zeroExtension_ae_ball c r D).symm
  let qₙ := fun n => dilateLp c (t n) (ht n) qg
  let Dₙ := fun n => t n • dilateLp c (t n) (ht n) Dg
  have hR (n : ℕ) : r < r / t n := by
    apply (lt_div_iff₀ (ht n)).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left (htmem n).2 hr
  have hwn (n : ℕ) : WeakGradient (ball c (r / t n)) (qₙ n) (Dₙ n) :=
    weakGradient_dilateLp (c := c) (ht n) qg Dg hweakg
  have hqlim : Tendsto qₙ atTop (𝓝 qg) := dilateLp_tendsto c ht htlim qg
  have hDlim : Tendsto Dₙ atTop (𝓝 Dg) := by
    simpa only [one_smul] using htlim.smul (dilateLp_tendsto c ht htlim Dg)
  simpa only [qg, Dg, restrictOn_zeroExtension] using
    exists_smooth_approximation_of_outer_pairs c r (fun n => r / t n) hR
      qₙ Dₙ hwn qg Dg hqlim hDlim

/-- The strong graph closure of actual smooth mean-zero pairs is the
entire distributional mean-zero graph on a positive-radius four-ball. -/
theorem closure_smoothMeanZeroPairs_eq (c : Domain) {r : ℝ} (hr : 0 < r) :
    closure (smoothMeanZeroPairs (rank := rank) c r) =
      (meanZeroGraph (rank := rank) (ball c r) : Set (Ambient (rank := rank) (ball c r))) := by
  apply subset_antisymm
  · exact closure_minimal (SmoothWeakGradient.smoothMeanZeroPairs_subset_meanZeroGraph c r)
      (meanZeroGraph_isClosed (ball c r))
  · intro z hz
    obtain ⟨hweak, hmean⟩ := (mem_meanZeroGraph_iff (ball c r) z).mp hz
    obtain ⟨f, v, G, hf, hv, hG, hvlim, hGlim⟩ :=
      exists_smooth_approximation_ball c hr z.fst z.snd hweak
    obtain ⟨g, w, hg, hw, hG', hm, hwlim⟩ :=
      center_smooth_approximants c r z.fst hmean f v G hf hv hG hvlim
    have hlim : Tendsto (fun n => (toLp 2 (w n, G n) : Ambient (rank := rank) (ball c r)))
        atTop (𝓝 z) := by
      exact ((homeomorphProd 2 _ _).symm.continuous.tendsto (z.fst, z.snd)).comp
        (hwlim.prodMk_nhds hGlim)
    exact mem_closure_of_tendsto hlim
      (Eventually.of_forall (fun n => ⟨g n, (hg n).of_le (by simp), hw n, hG' n, hm n⟩))

end
end YangMillsUniqueness.Spatial.WeakBallSmoothDensity
