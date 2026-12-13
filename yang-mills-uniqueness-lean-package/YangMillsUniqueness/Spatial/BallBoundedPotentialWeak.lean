import YangMillsUniqueness.Spatial.BallBoundedPotentialSmooth
import YangMillsUniqueness.Spatial.BallBoundedPotentialMollification
import YangMillsUniqueness.Spatial.WeakBallPoincare
import YangMillsUniqueness.Spatial.BallWeakNeumann
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Actual bounded representatives of weak W1,12 fields on a full ball

Local L12 convolution retains the genuine weak gradient on inner balls.
Its strong convergence and Fatou pass the proved smooth bounded-value
estimate to each inner ball, then to the original ball by exhaustion.
Zero extension is only used for representatives, not for the weak equation.
No weak density or bounded-value embedding is supplied as a hypothesis in
the final theorem.
-/

namespace YangMillsUniqueness.Spatial.BallBoundedPotentialWeak
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallPoincare
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance ballFinite (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem average_gradient_ae_inner (c : Domain) {r R : ℝ}
    (φ : ContDiffBump (0 : Domain)) (hφ : φ.rOut < R-r)
    (q : Lp (MatrixFiber rank) 12 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 12 (volume : Measure Domain))
    (hw : WeakGradient (ball c R) q D) :
    BallBoundedPotentialMollification.average φ D =ᵐ[domainMeasure (ball c r)]
      coordinateGradient (WeakDerivativeConvolution.smooth (φ.normed volume) q) := by
  filter_upwards [self_mem_ae_restrict measurableSet_ball,
    ae_restrict_of_ae (BallBoundedPotentialMollification.average_ae_pointwise φ D)] with x hx hD
  rw [hD]
  apply PiLp.ext
  intro i
  rw [SmoothWeakGradient.coordinateGradient_apply,
    WeakDerivativeConvolution.fderiv_smooth_coordinate_on φ.contDiff_normed
      φ.hasCompactSupport_normed ((Lp.memLp q).locallyIntegrable (by norm_num)) hw x
      (reflected_bump_support hx φ hφ), convolution_eq_swap]
  have hi : Integrable (fun y => φ.normed volume (x-y) • D y) volume :=
    φ.hasCompactSupport_normed.convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
      ((Lp.memLp D).locallyIntegrable (by norm_num)) φ.continuous_normed x
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).integral_comp_comm hi).symm

def SmoothEstimate (c : Domain) (R C : ℝ) : Prop :=
  ∀ r : ℝ, R/2 < r → r < R → ∀ f : Domain → MatrixFiber rank,
    ContDiff ℝ 1 f → ∀ x ∈ ball c r,
      ‖f x‖ ≤ C*((eLpNorm f 12 (domainMeasure (ball c r))).toReal+
        (2048/3 : ℝ)*R*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c r))).toReal)

theorem eLpNorm_infty_le_of_twelve_tendsto
    {f : ℕ → Lp (MatrixFiber rank) 12 (volume : Measure Domain)}
    {q : Lp (MatrixFiber rank) 12 (volume : Measure Domain)}
    (hlim : Tendsto f atTop (𝓝 q)) (s : Set Domain) (K : ℝ≥0∞)
    (hbound : ∀ n, eLpNorm (f n) ∞ (volume.restrict s) ≤ K) :
    eLpNorm q ∞ (volume.restrict s) ≤ K := by
  obtain ⟨ns,_,hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (Lp.memLp (f (ns n))).aestronglyMeasurable.restrict) q
    (Lp.memLp q).aestronglyMeasurable.restrict (ae_restrict_of_ae hns)).trans
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hbound (ns n))

private theorem average_norm_restrict_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) (s : Set Domain) :
    (eLpNorm (BallBoundedPotentialMollification.average φ q) 12 (volume.restrict s)).toReal ≤ ‖q‖ := by
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
  apply (eLpNorm_restrict_le _ _ _ _).trans
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (BallBoundedPotentialMollification.norm_average_le φ q)

theorem inner_bound_global (c : Domain) {r R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hs : SmoothEstimate (rank := rank) c R C) (hr : R/2 < r) (hrR : r < R)
    (q : Lp (MatrixFiber rank) 12 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 12 (volume : Measure Domain))
    (hw : WeakGradient (ball c R) q D) :
    eLpNorm q ∞ (domainMeasure (ball c r)) ≤
      ENNReal.ofReal (C*(‖q‖+(2048/3 : ℝ)*R*‖D‖)) := by
  let δ := (R-r)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let φ : ℕ → ContDiffBump (0 : Domain) := interiorBump δ hδ
  have hφ := interiorBump_radius_tendsto δ hδ
  have hmarg (n : ℕ) : (φ n).rOut < R-r :=
    (interiorBump_radius_le δ hδ n).trans_lt (by dsimp [δ]; linarith)
  apply eLpNorm_infty_le_of_twelve_tendsto (BallBoundedPotentialMollification.average_tendsto hφ q)
  intro n
  let f : Domain → MatrixFiber rank := WeakDerivativeConvolution.smooth ((φ n).normed volume) q
  have hf : ContDiff ℝ 1 f :=
    (WeakDerivativeConvolution.contDiff_smooth (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed ((Lp.memLp q).locallyIntegrable (by norm_num))).of_le (by simp)
  have hq : BallBoundedPotentialMollification.average (φ n) q =ᵐ[domainMeasure (ball c r)] f := by
    dsimp [f]
    rw [WeakDerivativeConvolution.smooth_eq_convolution]
    exact ae_restrict_of_ae (BallBoundedPotentialMollification.average_ae_pointwise (φ n) q)
  have hD := average_gradient_ae_inner c (φ n) (hmarg n) q D hw
  change eLpNorm (BallBoundedPotentialMollification.average (φ n) q) ∞ (domainMeasure (ball c r)) ≤ _
  rw [eLpNorm_congr_ae hq]
  rw [eLpNorm_exponent_top hf.continuous.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
  have hb := hs r hr hrR f hf x hx
  rw [← eLpNorm_congr_ae hq, ← eLpNorm_congr_ae hD] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (average_norm_restrict_le (φ n) q (ball c r))
      (mul_le_mul_of_nonneg_left (average_norm_restrict_le (φ n) D (ball c r)) (by positivity))) hC)

theorem eLpNorm_ball_le_of_inner_bounds (c : Domain) {R : ℝ} (hR : 0 < R)
    {f : Domain → MatrixFiber rank} (hf : AEStronglyMeasurable f volume) (K : ℝ≥0∞)
    (hb : ∀ r : ℝ, R/2 < r → r < R → eLpNorm f ∞ (domainMeasure (ball c r)) ≤ K) :
    eLpNorm f ∞ (domainMeasure (ball c R)) ≤ K := by
  obtain ⟨r,_,hmem,hlim⟩ := exists_seq_strictMono_tendsto' (half_lt_self hR)
  have hpoint (x : Domain) : Tendsto (fun n => (ball c (r n)).indicator f x) atTop
      (𝓝 ((ball c R).indicator f x)) := by
    by_cases hx : x ∈ ball c R
    · have hev : ∀ᶠ n in atTop, x ∈ ball c (r n) :=
        (tendsto_order.mp hlim).1 (dist x c) (mem_ball.mp hx)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      simp only [indicator_of_mem hn f,indicator_of_mem hx f]
    · have hn (n : ℕ) : x ∉ ball c (r n) :=
        fun h => hx (ball_subset_ball (hmem n).2.le h)
      simpa only [indicator_of_notMem hx f,indicator_of_notMem (hn _) f]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : MatrixFiber rank)) atTop (𝓝 0))
  change eLpNorm f ∞ (volume.restrict (ball c R)) ≤ K
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => hf.indicator measurableSet_ball)
    ((ball c R).indicator f) (hf.indicator measurableSet_ball) (Eventually.of_forall hpoint)).trans
  apply liminf_le_of_frequently_le' (Frequently.of_forall ?_)
  intro n
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  exact hb (r n) (hmem n).1 (hmem n).2

theorem global_bound (c : Domain) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hs : SmoothEstimate (rank := rank) c R C)
    (q : Lp (MatrixFiber rank) 12 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 12 (volume : Measure Domain))
    (hw : WeakGradient (ball c R) q D) :
    eLpNorm q ∞ (domainMeasure (ball c R)) ≤
      ENNReal.ofReal (C*(‖q‖+(2048/3 : ℝ)*R*‖D‖)) := by
  apply eLpNorm_ball_le_of_inner_bounds c hR (Lp.memLp q).aestronglyMeasurable
  intro r hr hrR
  exact inner_bound_global c hR hC hs hr hrR q D hw

theorem weak_ball_bound (c : Domain) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hs : SmoothEstimate (rank := rank) c R C)
    (q : Lp (MatrixFiber rank) 12 (domainMeasure (ball c R)))
    (D : Lp (CoefficientFiber rank) 12 (domainMeasure (ball c R)))
    (hw : WeakGradient (ball c R) q D) :
    eLpNorm q ∞ (domainMeasure (ball c R)) ≤
      ENNReal.ofReal (C*(‖q‖+(2048/3 : ℝ)*R*‖D‖)) := by
  have hqext : MemLp ((ball c R).indicator q) 12 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp q)
  have hDext : MemLp ((ball c R).indicator D) 12 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (Lp.memLp D)
  let qg : Lp (MatrixFiber rank) 12 (volume : Measure Domain) := hqext.toLp ((ball c R).indicator q)
  let Dg : Lp (CoefficientFiber rank) 12 (volume : Measure Domain) := hDext.toLp ((ball c R).indicator D)
  have hqg : qg =ᵐ[domainMeasure (ball c R)] q := by
    filter_upwards [ae_restrict_of_ae hqext.coeFn_toLp,self_mem_ae_restrict measurableSet_ball] with x hx hxB
    exact hx.trans (Set.indicator_of_mem hxB q)
  have hDg : Dg =ᵐ[domainMeasure (ball c R)] D := by
    filter_upwards [ae_restrict_of_ae hDext.coeFn_toLp,self_mem_ae_restrict measurableSet_ball] with x hx hxB
    exact hx.trans (Set.indicator_of_mem hxB D)
  have hqnorm : ‖qg‖ = ‖q‖ := by
    dsimp only [qg]
    rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    rfl
  have hDnorm : ‖Dg‖ = ‖D‖ := by
    dsimp only [Dg]
    rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    rfl
  have hwg := SmoothWeakGradient.weakGradient_congr hw hqg.symm hDg.symm
  have hb := global_bound c hR hC hs qg Dg hwg
  rwa [eLpNorm_congr_ae hqg,hqnorm,hDnorm] at hb

theorem factor_antitone (c : Domain) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    BallBoundedPotentialSmooth.factor c r ≤ BallBoundedPotentialSmooth.factor c s := by
  have hV : 0 < BallBoundedPotentialSmooth.volume c s := BallBoundedPotentialDyadic.ball_volume_pos c hs
  have hmono : BallBoundedPotentialSmooth.volume c s ≤ BallBoundedPotentialSmooth.volume c r := by
    unfold BallBoundedPotentialSmooth.volume domainMeasure
    simp only [Measure.real,Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hsr))
  unfold BallBoundedPotentialSmooth.factor
  exact add_le_add_right (inv_anti₀ hV hmono) 1

theorem actual_smooth_estimate (c : Domain) {R : ℝ} (hR : 0 < R) :
    SmoothEstimate (rank := rank) c R (BallBoundedPotentialSmooth.factor c (R/2)) := by
  intro r hr hrR f hf x hx
  have hrpos : 0 < r := (half_pos hR).trans hr
  apply (BallBoundedPotentialSmooth.norm_value_le c hrpos f hf hx).trans
  apply mul_le_mul
  · exact factor_antitone c (half_pos hR) hr.le
  · apply add_le_add_right
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrR.le (by norm_num : (0 : ℝ) ≤ 2048/3)) ENNReal.toReal_nonneg
  · positivity
  · exact BallBoundedPotentialSmooth.factor_nonneg c (R/2)

theorem weak_ball_estimate (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 12 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    eLpNorm q ∞ (domainMeasure (ball c r)) ≤ ENNReal.ofReal
      (BallBoundedPotentialSmooth.factor c (r/2)*(‖q‖+(2048/3 : ℝ)*r*‖D‖)) :=
  weak_ball_bound c hr (BallBoundedPotentialSmooth.factor_nonneg c (r/2)) (actual_smooth_estimate c hr) q D hw

theorem memLp_infty (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 12 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : MemLp q ∞ (domainMeasure (ball c r)) :=
  (weak_ball_estimate c hr q D hw).trans_lt ENNReal.ofReal_lt_top

def valueInfinity (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 12 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : Lp (MatrixFiber rank) ∞ (domainMeasure (ball c r)) :=
  (memLp_infty c hr q D hw).toLp q

theorem valueInfinity_ae (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 12 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) : valueInfinity c hr q D hw =ᵐ[domainMeasure (ball c r)] q :=
  (memLp_infty c hr q D hw).coeFn_toLp

theorem norm_valueInfinity_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 12 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    ‖valueInfinity c hr q D hw‖ ≤
      BallBoundedPotentialSmooth.factor c (r/2)*(‖q‖+(2048/3 : ℝ)*r*‖D‖) := by
  rw [valueInfinity,Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (BallBoundedPotentialSmooth.factor_nonneg c (r/2)) (by positivity))
    (weak_ball_estimate c hr q D hw)

end
end YangMillsUniqueness.Spatial.BallBoundedPotentialWeak
