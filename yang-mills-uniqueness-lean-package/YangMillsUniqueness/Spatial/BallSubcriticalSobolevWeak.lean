import YangMillsUniqueness.Spatial.BallSubcriticalSobolev
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction
import YangMillsUniqueness.Spatial.BallSubcriticalSobolevMollification
import YangMillsUniqueness.Spatial.WeakBallPoincare
import YangMillsUniqueness.Spatial.BallWeakNeumann
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Transfer of a smooth ball Sobolev estimate to actual weak fields

This file proves the full-ball W1,3-to-L12 inequality for actual weak
gradients. The p=3 mollification is a contraction, actual convolution
represents its class, and Fatou passes its proved smooth estimate to weak
fields. No density, extension, or weak Sobolev estimate is assumed.
-/

namespace YangMillsUniqueness.Spatial.BallSubcriticalSobolevWeak

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallPoincare
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((3 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩

local instance ballFinite (x₀ : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ r)) := ⟨by
  change volume.restrict (ball x₀ r) univ < (⊤ : ℝ≥0∞)
  rw [Measure.restrict_apply_univ]
  exact isBounded_ball.measure_lt_top⟩

variable {rank : ℕ}

/-- For each inner point, the average of the zero-extended gradient
represents the genuine derivative of the averaged field. Only the weak
identity inside the outer ball is used. -/
theorem average_gradient_ae_inner (x₀ : Domain) {r R : ℝ}
    (φ : ContDiffBump (0 : Domain)) (hφ : φ.rOut < R - r)
    (q : Lp (MatrixFiber rank) 3 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 3 (volume : Measure Domain))
    (hweak : WeakGradient (ball x₀ R) q D) :
    BallSubcriticalSobolevMollification.average φ D =ᵐ[domainMeasure (ball x₀ r)]
      coordinateGradient (WeakDerivativeConvolution.smooth (φ.normed volume) q) := by
  filter_upwards [self_mem_ae_restrict measurableSet_ball,
    ae_restrict_of_ae (BallSubcriticalSobolevMollification.average_ae_pointwise φ D)] with x hx hDx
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


/-- The smooth estimate, with one constant for all inner radii.
Its functions and derivatives are actual C1 functions and Frechet
coordinate derivatives, and its conclusion is an extended L12 norm bound. -/
def SmoothInhomogeneousEstimate (x₀ : Domain) (R C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < R → ∀ f : Domain → MatrixFiber rank,
    ContDiff ℝ 1 f →
      eLpNorm f 12 (domainMeasure (ball x₀ r)) ≤ ENNReal.ofReal C *
        (eLpNorm (coordinateGradient f) 3 (domainMeasure (ball x₀ r)) +
          ENNReal.ofReal r⁻¹ * eLpNorm f 3 (domainMeasure (ball x₀ r)))

private theorem eLpNorm_average_restrict_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (φ : ContDiffBump (0 : Domain))
    (q : Lp V 3 (volume : Measure Domain)) (s : Set Domain) :
    eLpNorm (BallSubcriticalSobolevMollification.average φ q) 3 (volume.restrict s) ≤
      ENNReal.ofReal ‖q‖ := by
  apply (eLpNorm_restrict_le _ _ _ _).trans
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (BallSubcriticalSobolevMollification.norm_average_le φ q)

/-- Fatou transfers a uniform L12 bound along an actual strong global L3
limit. The almost-everywhere convergent subsequence is extracted here. -/
theorem eLpNorm_twelve_le_of_L3_tendsto
    {f : ℕ → Lp (MatrixFiber rank) 3 (volume : Measure Domain)}
    {q : Lp (MatrixFiber rank) 3 (volume : Measure Domain)}
    (hlim : Tendsto f atTop (𝓝 q)) (s : Set Domain) (K : ℝ≥0∞)
    (hbound : ∀ n, eLpNorm (f n) 12 (volume.restrict s) ≤ K) :
    eLpNorm q 12 (volume.restrict s) ≤ K := by
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (Lp.memLp (f (ns n))).aestronglyMeasurable.restrict) q
    (Lp.memLp q).aestronglyMeasurable.restrict (ae_restrict_of_ae hns)).trans
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hbound (ns n))

/-- Local mollification transfers the supplied smooth estimate to a
global L3 pair whose weak equation holds only on the outer ball.
No global weak equation is required. -/
theorem inner_bound_global_representatives (x₀ : Domain) {r R C : ℝ}
    (hC : 0 ≤ C) (hsmooth : SmoothInhomogeneousEstimate (rank := rank) x₀ R C)
    (hr : 0 < r) (hrR : r < R)
    (q : Lp (MatrixFiber rank) 3 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 3 (volume : Measure Domain))
    (hweak : WeakGradient (ball x₀ R) q D) :
    eLpNorm q 12 (domainMeasure (ball x₀ r)) ≤
      ENNReal.ofReal (C * (‖D‖ + r⁻¹ * ‖q‖)) := by
  let δ : ℝ := (R - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let φ : ℕ → ContDiffBump (0 : Domain) := interiorBump δ hδ
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    interiorBump_radius_tendsto δ hδ
  have hmarg (n : ℕ) : (φ n).rOut < R - r :=
    (interiorBump_radius_le δ hδ n).trans_lt (by dsimp [δ]; linarith)
  apply eLpNorm_twelve_le_of_L3_tendsto (BallSubcriticalSobolevMollification.average_tendsto hφ q)
  intro n
  change eLpNorm (BallSubcriticalSobolevMollification.average (φ n) q) 12 (domainMeasure (ball x₀ r)) ≤ _
  let f : Domain → MatrixFiber rank :=
    WeakDerivativeConvolution.smooth ((φ n).normed volume) q
  have hf : ContDiff ℝ 1 f :=
    (WeakDerivativeConvolution.contDiff_smooth (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed ((Lp.memLp q).locallyIntegrable (by norm_num))).of_le
        (by simp)
  have hq : BallSubcriticalSobolevMollification.average (φ n) q =ᵐ[domainMeasure (ball x₀ r)] f := by
    dsimp [f]
    rw [WeakDerivativeConvolution.smooth_eq_convolution]
    exact ae_restrict_of_ae (BallSubcriticalSobolevMollification.average_ae_pointwise (φ n) q)
  have hD := average_gradient_ae_inner x₀ (φ n) (hmarg n) q D hweak
  rw [eLpNorm_congr_ae hq]
  apply (hsmooth r hr hrR f hf).trans
  rw [← eLpNorm_congr_ae hD, ← eLpNorm_congr_ae hq]
  calc
    ENNReal.ofReal C *
        (eLpNorm (BallSubcriticalSobolevMollification.average (φ n) D) 3 (domainMeasure (ball x₀ r)) +
          ENNReal.ofReal r⁻¹ *
            eLpNorm (BallSubcriticalSobolevMollification.average (φ n) q) 3 (domainMeasure (ball x₀ r)))
      ≤ ENNReal.ofReal C *
        (ENNReal.ofReal ‖D‖ + ENNReal.ofReal r⁻¹ * ENNReal.ofReal ‖q‖) := by
          gcongr
          · exact eLpNorm_average_restrict_le (φ n) D (ball x₀ r)
          · exact eLpNorm_average_restrict_le (φ n) q (ball x₀ r)
    _ = ENNReal.ofReal (C * (‖D‖ + r⁻¹ * ‖q‖)) := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)),
        ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]

/-- A common L12 bound on concentric inner balls passes to the full ball
by Fatou applied to their indicators. No outer L12 integrability is assumed. -/
theorem eLpNorm_ball_le_of_inner_bounds (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    {f : Domain → MatrixFiber rank} (hf : AEStronglyMeasurable f volume)
    (K : ℝ≥0∞)
    (hbound : ∀ r : ℝ, R / 2 < r → r < R →
      eLpNorm f 12 (domainMeasure (ball x₀ r)) ≤ K) :
    eLpNorm f 12 (domainMeasure (ball x₀ R)) ≤ K := by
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
  change eLpNorm f 12 (volume.restrict (ball x₀ R)) ≤ K
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => hf.indicator measurableSet_ball) ((ball x₀ R).indicator f)
    (hf.indicator measurableSet_ball) (Eventually.of_forall hlimpoint)).trans
  apply liminf_le_of_frequently_le' (Frequently.of_forall ?_)
  intro n
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  exact hbound (r n) (hmem n).1 (hmem n).2

/-- The weak inhomogeneous full-ball bound for global L3 representatives.
The harmless factor two comes from using only radii larger than R/2. -/
theorem ball_bound_global_representatives (x₀ : Domain) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hsmooth : SmoothInhomogeneousEstimate (rank := rank) x₀ R C)
    (q : Lp (MatrixFiber rank) 3 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 3 (volume : Measure Domain))
    (hweak : WeakGradient (ball x₀ R) q D) :
    eLpNorm q 12 (domainMeasure (ball x₀ R)) ≤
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

/-- Zero extension is used only to construct global L3 representatives.
The weak equation is transferred only on the original ball. -/
theorem weak_ball_inhomogeneous (x₀ : Domain) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hsmooth : SmoothInhomogeneousEstimate (rank := rank) x₀ R C)
    (q : Lp (MatrixFiber rank) 3 (domainMeasure (ball x₀ R)))
    (D : Lp (CoefficientFiber rank) 3 (domainMeasure (ball x₀ R)))
    (hweak : WeakGradient (ball x₀ R) q D) :
    eLpNorm q 12 (domainMeasure (ball x₀ R)) ≤
      ENNReal.ofReal (C * (‖D‖ + (2 / R) * ‖q‖)) := by
  have hqext : MemLp ((ball x₀ R).indicator q) 3 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp q)
  have hDext : MemLp ((ball x₀ R).indicator D) 3 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp D)
  let qg : Lp (MatrixFiber rank) 3 (volume : Measure Domain) :=
    hqext.toLp ((ball x₀ R).indicator q)
  let Dg : Lp (CoefficientFiber rank) 3 (volume : Measure Domain) :=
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


/-- Every actual weak W1,3 pair on a ball has its proved L12 bound. -/
theorem weak_ball_estimate (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    (q : Lp (MatrixFiber rank) 3 (domainMeasure (ball x₀ R)))
    (D : Lp (CoefficientFiber rank) 3 (domainMeasure (ball x₀ R)))
    (hweak : WeakGradient (ball x₀ R) q D) :
    eLpNorm q 12 (domainMeasure (ball x₀ R)) ≤
      ENNReal.ofReal ((BallSubcriticalSobolev.smoothConstant : ℝ) *
        (‖D‖ + (2 / R) * ‖q‖)) := by
  apply weak_ball_inhomogeneous x₀ hR BallSubcriticalSobolev.smoothConstant.coe_nonneg
    (q := q) (D := D) (hweak := hweak)
  intro r hr _ f hf
  rw [ENNReal.ofReal_coe_nnreal]
  exact BallSubcriticalSobolev.smooth_ball_estimate x₀ hr hf

theorem memLp_twelve (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : MemLp q 12 (domainMeasure (ball c r)) := by
  have hb := weak_ball_estimate c hr q D hw
  exact hb.trans_lt ENNReal.ofReal_lt_top

def valueTwelve (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)) :=
  (memLp_twelve c hr q D hw).toLp q

theorem valueTwelve_ae (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : valueTwelve c hr q D hw =ᵐ[domainMeasure (ball c r)] q :=
  (memLp_twelve c hr q D hw).coeFn_toLp

theorem norm_valueTwelve_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    ‖valueTwelve c hr q D hw‖ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ) * (‖D‖ + (2/r)*‖q‖) := by
  rw [valueTwelve, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (weak_ball_estimate c hr q D hw)

theorem norm_difference_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q v : Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (D E : Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)))
    (hq : WeakGradient (ball c r) q D) (hv : WeakGradient (ball c r) v E)
    (a b : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)))
    (ha : a =ᵐ[domainMeasure (ball c r)] q) (hb : b =ᵐ[domainMeasure (ball c r)] v) :
    ‖a-b‖ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ) * (‖D-E‖ + (2/r)*‖q-v‖) := by
  have hw : WeakGradient (ball c r) (q-v : Lp (MatrixFiber rank) 3 _)
      (D-E : Lp (CoefficientFiber rank) 3 _) :=
    SmoothWeakGradient.weakGradient_congr (WeakCoulombSubtraction.weakGradient_sub hq hv)
      (Lp.coeFn_sub q v).symm (Lp.coeFn_sub D E).symm
  have he : a-b = valueTwelve c hr (q-v) (D-E) hw := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_sub q v,
      valueTwelve_ae c hr (q-v) (D-E) hw, ha, hb] with x hx hy hz hax hbx
    rw [hx, hz, hy]
    change a x - b x = q x - v x
    rw [hax, hbx]
  rw [he]
  exact norm_valueTwelve_le c hr (q-v) (D-E) hw

theorem tendsto_twelve_of_graph_tendsto {ι : Type*} {l : Filter ι}
    (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : ι → Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (D : ι → Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)))
    (q₀ : Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (D₀ : Lp (CoefficientFiber rank) 3 (domainMeasure (ball c r)))
    (hq : ∀ n, WeakGradient (ball c r) (q n) (D n)) (h₀ : WeakGradient (ball c r) q₀ D₀)
    (a : ι → Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)))
    (a₀ : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)))
    (ha : ∀ n, a n =ᵐ[domainMeasure (ball c r)] q n) (ha₀ : a₀ =ᵐ[domainMeasure (ball c r)] q₀)
    (hqlim : Tendsto q l (𝓝 q₀)) (hDlim : Tendsto D l (𝓝 D₀)) : Tendsto a l (𝓝 a₀) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hqnorm := tendsto_iff_norm_sub_tendsto_zero.mp hqlim
  have hDnorm := tendsto_iff_norm_sub_tendsto_zero.mp hDlim
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_difference_le c hr (q n) q₀ (D n) D₀ (hq n) h₀ (a n) a₀ (ha n) ha₀)
  simpa only [mul_zero, zero_add] using
    (hDnorm.add (hqnorm.const_mul (2/r))).const_mul (BallSubcriticalSobolev.smoothConstant : ℝ)


end
end YangMillsUniqueness.Spatial.BallSubcriticalSobolevWeak
