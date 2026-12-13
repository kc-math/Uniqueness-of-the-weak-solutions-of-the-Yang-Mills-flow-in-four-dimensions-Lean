import YangMillsUniqueness.Spatial.GlobalSmoothCompactL2Density
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Extending actual fixed-scale L2 kernel bounds from compact smooth data

An actual L2 kernel makes each literal convolution point evaluation a
continuous L2 pairing. Constructed compact smooth approximation and Fatou
therefore transfer a uniform compact-smooth estimate to every L2 input.
-/

namespace YangMillsUniqueness.Spatial.L2KernelSmoothExtension
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {κ : Domain → ℝ}

def evaluation (hκ : MemLp κ 2 (volume : Measure Domain)) (x : Domain) :
    Lp V 2 (volume : Measure Domain) →L[ℝ] V :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume 2 2 (hκ.toLp κ)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (fun y : Domain => x-y) (volume.measurePreserving_sub_left x)).toContinuousLinearMap

theorem evaluation_apply (hκ : MemLp κ 2 (volume : Measure Domain)) (x : Domain)
    (q : Lp V 2 (volume : Measure Domain)) :
    evaluation hκ x q = (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] q) x := by
  rw [evaluation,ContinuousLinearMap.comp_apply,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hκ.coeFn_toLp,Lp.coeFn_compMeasurePreserving q (volume.measurePreserving_sub_left x)] with y hy hqy
  change (hκ.toLp κ) y • (Lp.compMeasurePreserving (fun z : Domain => x-z)
    (volume.measurePreserving_sub_left x) q) y = κ y • q (x-y)
  rw [hy,hqy]
  rfl

theorem convolution_tendsto (hκ : MemLp κ 2 (volume : Measure Domain))
    (f : ℕ → Domain → V) (qₙ : ℕ → Lp V 2 (volume : Measure Domain))
    (hq : ∀ n, qₙ n =ᵐ[volume] f n) (q : Lp V 2 (volume : Measure Domain))
    (ht : Tendsto qₙ atTop (𝓝 q)) (x : Domain) :
    Tendsto (fun n => (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f n) x) atTop
      (𝓝 ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] q) x)) := by
  have he (n : ℕ) : evaluation hκ x (qₙ n) = (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f n) x := by
    rw [evaluation_apply]
    exact congrFun (convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) (hq n)) x
  have h := ((evaluation hκ x).continuous.tendsto q).comp ht
  change Tendsto (fun n => evaluation hκ x (qₙ n)) atTop (𝓝 (evaluation hκ x q)) at h
  simpa only [he,evaluation_apply] using h

theorem exists_bounded_extension (hκ : MemLp κ 2 (volume : Measure Domain))
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f),
      ∃ g : Lp V 2 (volume : Measure Domain), g =ᵐ[volume] κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f ∧
        ‖g‖ ≤ C*‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖)
    (q : Lp V 2 (volume : Measure Domain)) :
    ∃ g : Lp V 2 (volume : Measure Domain), g =ᵐ[volume] κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] q ∧
      ‖g‖ ≤ C*‖q‖ := by
  obtain ⟨f,hf,hs,ht⟩ := GlobalSmoothCompactL2Density.exists_sequence q
  choose g hg hbound using fun n => hb (f n) (hf n) (hs n)
  let F : ℕ → Domain → V := fun n => κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f n
  let G : Domain → V := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] q
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (Lp.memLp (g n)).aestronglyMeasurable.congr (hg n)
  have hlim : ∀ᵐ x ∂(volume : Measure Domain), Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
    Eventually.of_forall fun x => convolution_tendsto hκ f _
      (fun n => NewtonRegularizedL2Convolution.forcingL2_ae (f n) (hf n) (hs n)) q ht x
  have he (n : ℕ) : eLpNorm (F n) 2 volume = ENNReal.ofReal ‖g n‖ := by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp (g n)).ne]
    exact eLpNorm_congr_ae (hg n).symm
  have hb' (n : ℕ) : eLpNorm (F n) 2 volume ≤
      ENNReal.ofReal (C*‖NewtonRegularizedL2Convolution.forcingL2 (f n) (hf n) (hs n)‖) := by
    rw [he]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hright := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.norm.const_mul C)
  have hGmeas : AEStronglyMeasurable G volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  have hnorm : eLpNorm G 2 volume ≤ ENNReal.ofReal (C*‖q‖) := by
    calc
      _ ≤ atTop.liminf (fun n => eLpNorm (F n) 2 volume) := Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas G hGmeas hlim
      _ ≤ atTop.liminf (fun n => ENNReal.ofReal (C*‖NewtonRegularizedL2Convolution.forcingL2 (f n) (hf n) (hs n)‖)) :=
        liminf_le_liminf (Eventually.of_forall hb')
      _ = _ := hright.liminf_eq
  have hm : MemLp G 2 volume := hnorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm.toLp G,hm.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg q))] using hh

theorem exists_bounded_extension_of_memLp (hκ : MemLp κ 2 (volume : Measure Domain))
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f),
      ∃ g : Lp V 2 (volume : Measure Domain), g =ᵐ[volume] κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f ∧
        ‖g‖ ≤ C*‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖)
    {f : Domain → V} (hf : MemLp f 2 (volume : Measure Domain)) :
    ∃ g : Lp V 2 (volume : Measure Domain), g =ᵐ[volume] κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f ∧
      ‖g‖ ≤ C*‖hf.toLp f‖ := by
  obtain ⟨g,hg,hb'⟩ := exists_bounded_extension hκ C hC hb (hf.toLp f)
  have he : (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (hf.toLp f)) =
      κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f :=
    convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hf.coeFn_toLp
  exact ⟨g,he ▸ hg,hb'⟩

theorem eLpNorm_bounded_extension (hκ : MemLp κ 2 (volume : Measure Domain))
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f),
      ∃ g : Lp V 2 (volume : Measure Domain), g =ᵐ[volume] κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f ∧
        ‖g‖ ≤ C*‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖)
    {f : Domain → V} (hf : MemLp f 2 (volume : Measure Domain)) :
    eLpNorm (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨g,hg,hb'⟩ := exists_bounded_extension_of_memLp hκ C hC hb hf
  calc
    _ = ENNReal.ofReal ‖g‖ := by
      rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp g).ne]
      exact eLpNorm_congr_ae hg.symm
    _ ≤ ENNReal.ofReal (C*‖hf.toLp f‖) := ENNReal.ofReal_le_ofReal hb'
    _ = _ := by rw [ENNReal.ofReal_mul hC,Lp.norm_toLp,ENNReal.ofReal_toReal hf.ne]

end
end YangMillsUniqueness.Spatial.L2KernelSmoothExtension
