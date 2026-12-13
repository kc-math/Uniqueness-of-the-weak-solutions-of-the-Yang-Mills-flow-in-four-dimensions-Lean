import YangMillsUniqueness.Spatial.WeakBallPoincare
import YangMillsUniqueness.Spatial.BallWeakNeumann
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Transfer of a smooth ball Sobolev estimate to actual weak fields

The smooth inhomogeneous estimate is an explicit remaining hypothesis.
This file constructs the mollifications and almost-everywhere subsequence
used to transfer it to weak gradients, then exhausts the ball and applies
the proved ordinary L2 Poincare inequality. No density, weak extension,
L4 membership, or weak Sobolev inequality is supplied as a hypothesis.
-/

namespace YangMillsUniqueness.Spatial.WeakBallSobolevTransfer

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallPoincare
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩

local instance ballFinite (x₀ : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ r)) := ⟨by
  change volume.restrict (ball x₀ r) univ < (⊤ : ℝ≥0∞)
  rw [Measure.restrict_apply_univ]
  exact isBounded_ball.measure_lt_top⟩

variable {rank : ℕ}

/-- The remaining smooth estimate, with one constant for all inner radii.
Its functions and derivatives are actual C1 functions and Frechet
coordinate derivatives, and its conclusion is an extended L4 norm bound. -/
def SmoothInhomogeneousEstimate (x₀ : Domain) (R C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < R → ∀ f : Domain → MatrixFiber rank,
    ContDiff ℝ 1 f →
      eLpNorm f 4 (domainMeasure (ball x₀ r)) ≤ ENNReal.ofReal C *
        (eLpNorm (coordinateGradient f) 2 (domainMeasure (ball x₀ r)) +
          ENNReal.ofReal r⁻¹ * eLpNorm f 2 (domainMeasure (ball x₀ r)))

private theorem eLpNorm_average_restrict_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) (s : Set Domain) :
    eLpNorm (LpMollification.average φ q) 2 (volume.restrict s) ≤
      ENNReal.ofReal ‖q‖ := by
  apply (eLpNorm_restrict_le _ _ _ _).trans
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (LpMollification.norm_average_le φ q)

/-- Fatou transfers a uniform L4 bound along an actual strong global L2
limit. The almost-everywhere convergent subsequence is extracted here. -/
theorem eLpNorm_four_le_of_L2_tendsto
    {f : ℕ → Lp (MatrixFiber rank) 2 (volume : Measure Domain)}
    {q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)}
    (hlim : Tendsto f atTop (𝓝 q)) (s : Set Domain) (K : ℝ≥0∞)
    (hbound : ∀ n, eLpNorm (f n) 4 (volume.restrict s) ≤ K) :
    eLpNorm q 4 (volume.restrict s) ≤ K := by
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (Lp.memLp (f (ns n))).aestronglyMeasurable.restrict) q
    (Lp.memLp q).aestronglyMeasurable.restrict (ae_restrict_of_ae hns)).trans
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hbound (ns n))

/-- Local mollification transfers the supplied smooth estimate to a
global L2 pair whose weak equation holds only on the outer ball.
No global weak equation is required. -/
theorem inner_bound_global_representatives (x₀ : Domain) {r R C : ℝ}
    (hC : 0 ≤ C) (hsmooth : SmoothInhomogeneousEstimate (rank := rank) x₀ R C)
    (hr : 0 < r) (hrR : r < R)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient (ball x₀ R) q D) :
    eLpNorm q 4 (domainMeasure (ball x₀ r)) ≤
      ENNReal.ofReal (C * (‖D‖ + r⁻¹ * ‖q‖)) := by
  let δ : ℝ := (R - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let φ : ℕ → ContDiffBump (0 : Domain) := interiorBump δ hδ
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    interiorBump_radius_tendsto δ hδ
  have hmarg (n : ℕ) : (φ n).rOut < R - r :=
    (interiorBump_radius_le δ hδ n).trans_lt (by dsimp [δ]; linarith)
  apply eLpNorm_four_le_of_L2_tendsto (LpMollification.average_tendsto hφ q)
  intro n
  change eLpNorm (LpMollification.average (φ n) q) 4 (domainMeasure (ball x₀ r)) ≤ _
  let f : Domain → MatrixFiber rank :=
    WeakDerivativeConvolution.smooth ((φ n).normed volume) q
  have hf : ContDiff ℝ 1 f :=
    (WeakDerivativeConvolution.contDiff_smooth (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed ((Lp.memLp q).locallyIntegrable (by norm_num))).of_le
        (by simp)
  have hq : LpMollification.average (φ n) q =ᵐ[domainMeasure (ball x₀ r)] f := by
    dsimp [f]
    rw [WeakDerivativeConvolution.smooth_eq_convolution]
    exact ae_restrict_of_ae (LpMollification.average_ae_pointwise (φ n) q)
  have hD := average_gradient_ae_inner x₀ (φ n) (hmarg n) q D hweak
  rw [eLpNorm_congr_ae hq]
  apply (hsmooth r hr hrR f hf).trans
  rw [← eLpNorm_congr_ae hD, ← eLpNorm_congr_ae hq]
  calc
    ENNReal.ofReal C *
        (eLpNorm (LpMollification.average (φ n) D) 2 (domainMeasure (ball x₀ r)) +
          ENNReal.ofReal r⁻¹ *
            eLpNorm (LpMollification.average (φ n) q) 2 (domainMeasure (ball x₀ r)))
      ≤ ENNReal.ofReal C *
        (ENNReal.ofReal ‖D‖ + ENNReal.ofReal r⁻¹ * ENNReal.ofReal ‖q‖) := by
          gcongr
          · exact eLpNorm_average_restrict_le (φ n) D (ball x₀ r)
          · exact eLpNorm_average_restrict_le (φ n) q (ball x₀ r)
    _ = ENNReal.ofReal (C * (‖D‖ + r⁻¹ * ‖q‖)) := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)),
        ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]

/-- A common L4 bound on concentric inner balls passes to the full ball
by Fatou applied to their indicators. No outer L4 integrability is assumed. -/
theorem eLpNorm_ball_le_of_inner_bounds (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    {f : Domain → MatrixFiber rank} (hf : AEStronglyMeasurable f volume)
    (K : ℝ≥0∞)
    (hbound : ∀ r : ℝ, R / 2 < r → r < R →
      eLpNorm f 4 (domainMeasure (ball x₀ r)) ≤ K) :
    eLpNorm f 4 (domainMeasure (ball x₀ R)) ≤ K := by
  obtain ⟨r, _, hmem, hlim⟩ := exists_seq_strictMono_tendsto' (half_lt_self hR)
  have hlimpoint (x : Domain) :
      Tendsto (fun n => (ball x₀ (r n)).indicator f x) atTop
        (𝓝 ((ball x₀ R).indicator f x)) := by
    by_cases hx : x ∈ ball x₀ R
    · have hev : ∀ᶠ n in atTop, x ∈ ball x₀ (r n) :=
        (tendsto_order.mp hlim).1 (dist x x₀) (mem_ball.mp hx)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      simp only [indicator_of_mem hn f, indicator_of_mem hx f]
    · have hn (n : ℕ) : x ∉ ball x₀ (r n) :=
        fun h => hx (ball_subset_ball (hmem n).2.le h)
      simpa only [indicator_of_notMem hx f, indicator_of_notMem (hn _) f]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : MatrixFiber rank)) atTop (𝓝 0))
  change eLpNorm f 4 (volume.restrict (ball x₀ R)) ≤ K
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => hf.indicator measurableSet_ball) ((ball x₀ R).indicator f)
    (hf.indicator measurableSet_ball) (Eventually.of_forall hlimpoint)).trans
  apply liminf_le_of_frequently_le' (Frequently.of_forall ?_)
  intro n
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  exact hbound (r n) (hmem n).1 (hmem n).2

/-- The weak inhomogeneous full-ball bound for global L2 representatives.
The harmless factor two comes from using only radii larger than R/2. -/
theorem ball_bound_global_representatives (x₀ : Domain) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hsmooth : SmoothInhomogeneousEstimate (rank := rank) x₀ R C)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient (ball x₀ R) q D) :
    eLpNorm q 4 (domainMeasure (ball x₀ R)) ≤
      ENNReal.ofReal (C * (‖D‖ + (2 / R) * ‖q‖)) := by
  apply eLpNorm_ball_le_of_inner_bounds x₀ hR (Lp.memLp q).aestronglyMeasurable
  intro r hr hrR
  have hrpos : 0 < r := (half_pos hR).trans hr
  apply (inner_bound_global_representatives x₀ hC hsmooth hrpos hrR q D hweak).trans
  apply ENNReal.ofReal_le_ofReal
  have hinv : r⁻¹ ≤ 2 / R := by
    simpa only [one_div, inv_div] using
      (one_div_le_one_div_of_le (half_pos hR) hr.le)
  gcongr

/-- Zero extension is used only to construct global L2 representatives.
The weak equation is transferred only on the original ball. -/
theorem weak_ball_inhomogeneous (x₀ : Domain) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hsmooth : SmoothInhomogeneousEstimate (rank := rank) x₀ R C)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)))
    (hweak : WeakGradient (ball x₀ R) q D) :
    eLpNorm q 4 (domainMeasure (ball x₀ R)) ≤
      ENNReal.ofReal (C * (‖D‖ + (2 / R) * ‖q‖)) := by
  have hqext : MemLp ((ball x₀ R).indicator q) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp q)
  have hDext : MemLp ((ball x₀ R).indicator D) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp D)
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
  have hqnorm : ‖qg‖ = ‖q‖ := by
    dsimp only [qg]
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    rfl
  have hDnorm : ‖Dg‖ = ‖D‖ := by
    dsimp only [Dg]
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    rfl
  have hwg : WeakGradient (ball x₀ R) qg Dg :=
    SmoothWeakGradient.weakGradient_congr hweak hqg.symm hDg.symm
  have hb := ball_bound_global_representatives x₀ hR hC hsmooth qg Dg hwg
  rwa [eLpNorm_congr_ae hqg, hqnorm, hDnorm] at hb

/-- Once the smooth inhomogeneous estimate is supplied, the actual
mean-zero weak critical estimate follows, including L4 membership.
The explicit constant 17C uses the proved ordinary Poincare constant 8R.
This theorem does not claim that the smooth extension estimate is proved. -/
theorem strongCriticalBound_of_smooth (x₀ : Domain) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hsmooth : SmoothInhomogeneousEstimate (rank := rank) x₀ R C) :
    WeakSobolevNeumann.StrongCriticalBound (rank := rank) (ball x₀ R) (17 * C) := by
  intro q D hweak hmean
  have hP := meanZeroPoincare_ball x₀ hR q D hweak hmean
  have hb := weak_ball_inhomogeneous x₀ hR hC hsmooth q D hweak
  have hbound : eLpNorm q 4 (domainMeasure (ball x₀ R)) ≤
      ENNReal.ofReal ((17 * C) * ‖D‖) := by
    apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      C * (‖D‖ + (2 / R) * ‖q‖) ≤
          C * (‖D‖ + (2 / R) * (8 * R * ‖D‖)) := by gcongr
      _ = (17 * C) * ‖D‖ := by field_simp; ring
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hbound⟩

/-- The concrete ball solver can now be invoked from the smooth estimate
alone: ordinary Poincare and the transfer to every weak test are proved.
The remaining domain hypothesis is precisely `hsmooth`. -/
theorem exists_unique_graph_solution_of_smooth (x₀ : Domain) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hsmooth : SmoothInhomogeneousEstimate (rank := rank) x₀ R C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball x₀ R)))
    (hsmall : 34 * C * ‖a‖ < 1)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R))) :
    ∃! z : WeakSobolevClosed.MeanZeroSpace (rank := rank) (ball x₀ R),
      ∀ w, WeakSobolevNeumann.form (ball x₀ R)
        (strongCriticalBound_of_smooth x₀ hR hC hsmooth) (by positivity) a z w =
          -inner ℝ B (WeakSobolevClosed.gradient (ball x₀ R) w) := by
  apply BallWeakNeumann.exists_unique_graph_solution x₀ hR
    (strongCriticalBound_of_smooth x₀ hR hC hsmooth) (by positivity) a _ B
  convert hsmall using 1; ring


end
end YangMillsUniqueness.Spatial.WeakBallSobolevTransfer
