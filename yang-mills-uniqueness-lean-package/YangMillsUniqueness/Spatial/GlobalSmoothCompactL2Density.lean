import YangMillsUniqueness.Spatial.LpMollification
import YangMillsUniqueness.Spatial.NewtonRegularizedL2Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Constructed compact smooth approximation in global L2

Compact continuous approximation for the actual Haar measure is followed
by actual normalized bump convolution. Translation continuity gives
strong L2 convergence, while compact support and smoothness hold for the
literal convolution representatives.
-/

namespace YangMillsUniqueness.Spatial.GlobalSmoothCompactL2Density
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment LpMollification
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exists_approximation (q : Lp V 2 (volume : Measure Domain)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f),
      dist (NewtonRegularizedL2Convolution.forcingL2 f hf hs) q < δ := by
  obtain ⟨g,hsg,hg,hcg,hmg⟩ := (Lp.memLp q).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ/3)).ne'
  let g₂ : Lp V 2 (volume : Measure Domain) := hmg.toLp g
  have hdist : dist q g₂ ≤ δ/3 := by
    apply (edist_le_ofReal (by positivity : 0 ≤ δ/3)).mp
    have he : edist q g₂ = eLpNorm ((q : Domain → V)-g) 2 volume := by
      conv_lhs => rw [← Lp.toLp_coeFn q (Lp.memLp q)]
      exact Lp.edist_toLp_toLp _ _ _ _
    rw [he]
    exact hg
  have ht := average_tendsto shrinkingBump_radius_tendsto g₂
  have he : ∀ᶠ n : ℕ in atTop, dist (average (shrinkingBump n) g₂) g₂ < δ/3 :=
    ht.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨n,hn⟩ := he.exists
  let φ := shrinkingBump n
  let f : Domain → V := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hcg.locallyIntegrable
  have hs : HasCompactSupport f :=
    φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hsg
  have ha : average φ g₂ =ᵐ[volume] f := by
    have heq : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g₂) = f :=
      convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hmg.coeFn_toLp
    rw [← heq]
    exact average_ae_pointwise φ g₂
  have hclass : NewtonRegularizedL2Convolution.forcingL2 f hf hs = average φ g₂ :=
    Lp.ext ((NewtonRegularizedL2Convolution.forcingL2_ae f hf hs).trans ha.symm)
  refine ⟨f,hf,hs,?_⟩
  rw [hclass]
  have ht' := dist_triangle (average φ g₂) g₂ q
  rw [dist_comm g₂ q] at ht'
  change dist (average φ g₂) g₂ < δ/3 at hn
  linarith

theorem exists_sequence (q : Lp V 2 (volume : Measure Domain)) :
    ∃ (f : ℕ → Domain → V) (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
      (hs : ∀ n, HasCompactSupport (f n)),
      Tendsto (fun n => NewtonRegularizedL2Convolution.forcingL2 (f n) (hf n) (hs n)) atTop (𝓝 q) := by
  have hex (n : ℕ) := exists_approximation q (δ := 1/((n:ℝ)+1)) (by positivity)
  choose f hf hs hb using hex
  refine ⟨f,hf,hs,?_⟩
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).exists
  refine ⟨N,fun n hn => ?_⟩
  exact (hb n).trans (lt_of_le_of_lt (by gcongr) hN)

end
end YangMillsUniqueness.Spatial.GlobalSmoothCompactL2Density
