import YangMillsUniqueness.Spatial.CubicLpDualTest
import YangMillsUniqueness.Spatial.NewtonRegularizedL2Convolution

/-!
# Actual signed L1-by-L3 Young control for compact smooth scalar forcing

The literal convolution is L2 and bounded, hence L3. Its explicit cubic
dual test, actual Fubini, and Holder prove the L1-by-L3 estimate without
assuming a convolution operator bound.
-/

namespace YangMillsUniqueness.Spatial.SignedKernelYoungThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter Function
open WeakCoulombAlignment CubicLpDualTest
open scoped ENNReal NNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (3/2)) := ⟨by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  norm_num⟩
local instance : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3/2) := by
  apply ENNReal.holderConjugate_iff.mpr
  have hn : (3/2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩
  have hi := ENNReal.inv_ne_top.mpr hn
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨by finiteness,hi⟩) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) hi]
  norm_num [ENNReal.toReal_inv,ENNReal.toReal_div]

def convolution (κ f : Domain → ℝ) : Domain → ℝ :=
  κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f

theorem norm_convolution_le {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → ℝ)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : Domain) :
    ‖convolution κ f x‖ ≤ (∫ y, ‖κ y‖)*M := by
  change ‖∫ y, κ y*f (x-y)‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) (hκ.norm.mul_const M)
  exact Eventually.of_forall fun y => by
    change ‖κ y*f (x-y)‖ ≤ ‖κ y‖*M
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem convolution_memLp_three {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    MemLp (convolution κ f) 3 (volume : Measure Domain) := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf.continuous
  exact memLp_three_of_bounded (NewtonRegularizedL2Convolution.convolution_memLp_two hκ f hf hs)
    ((∫ y, ‖κ y‖)*M) (Eventually.of_forall fun x => norm_convolution_le hκ f hM x)

theorem holder_integral_le {a b : Domain → ℝ} (ha : MemLp a 3 (volume : Measure Domain))
    (hb : MemLp b (3/2) volume) :
    ‖∫ x, a x*b x‖ ≤ (eLpNorm a 3 volume).toReal*(eLpNorm b (3/2) volume).toReal := by
  have h₁ : ENNReal.ofReal ‖∫ x, a x*b x‖ ≤ eLpNorm (fun x => a x*b x) 1 volume := by
    rw [ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm _).trans_eq
      (eLpNorm_one_eq_lintegral_enorm (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)).symm
  have h₂ : eLpNorm (fun x => a x*b x) 1 volume ≤ eLpNorm a 3 volume*eLpNorm b (3/2) volume := by
    simpa only [Pi.smul_def',smul_eq_mul,Pi.mul_def] using
      (eLpNorm_smul_le_mul_eLpNorm (p := (3 : ℝ≥0∞)) (q := (3/2)) (r := 1)
        ha.aestronglyMeasurable hb.aestronglyMeasurable)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ha.ne hb.ne) (h₁.trans h₂)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul] using h

theorem product_integrable {κ g : Domain → ℝ} (hκ : Integrable κ volume) (hg : Integrable g volume)
    (f : Domain → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun p : Domain × Domain => κ p.2*f (p.1-p.2)*g p.1) (volume.prod volume) := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  have hm := ((hκ.aestronglyMeasurable.comp_snd.mul
    (hf.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul hg.aestronglyMeasurable.comp_fst)
  apply ((hg.norm.mul_prod hκ.norm).const_mul M).mono' hm
  exact Eventually.of_forall fun p => by
    change ‖κ p.2*f (p.1-p.2)*g p.1‖ ≤ M*(‖g p.1‖*‖κ p.2‖)
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ‖κ p.2‖*M*‖g p.1‖ := by gcongr; exact hM _
      _ = _ := by ring

theorem integral_convolution_mul {κ g : Domain → ℝ} (hκ : Integrable κ volume) (hg : Integrable g volume)
    (f : Domain → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ x, convolution κ f x*g x) = ∫ y, κ y*(∫ x, f (x-y)*g x) := by
  calc
    _ = ∫ x, ∫ y, κ y*f (x-y)*g x := by simp only [convolution,convolution_def,
        ContinuousLinearMap.lsmul_apply,smul_eq_mul,integral_mul_const]
    _ = ∫ y, ∫ x, κ y*f (x-y)*g x := integral_integral_swap (product_integrable hκ hg f hf hs)
    _ = _ := by simp only [mul_assoc,integral_const_mul]

theorem norm_integral_convolution_mul_le {κ g : Domain → ℝ} (hκ : Integrable κ volume)
    (hg1 : Integrable g volume) (hg : MemLp g (3/2) volume)
    (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ‖∫ x, convolution κ f x*g x‖ ≤ (∫ y, ‖κ y‖)*
      ((eLpNorm f 3 volume).toReal*(eLpNorm g (3/2) volume).toReal) := by
  have hf3 : MemLp f 3 volume := hf.continuous.memLp_of_hasCompactSupport hs
  rw [integral_convolution_mul hκ hg1 f hf.continuous hs,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    (hκ.norm.mul_const _)
  exact Eventually.of_forall fun y => by
    change ‖κ y*(∫ x, f (x-y)*g x)‖ ≤ ‖κ y‖*((eLpNorm f 3 volume).toReal*(eLpNorm g (3/2) volume).toReal)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hb := holder_integral_le (hf3.comp_measurePreserving (measurePreserving_sub_right volume y)) hg
    rw [eLpNorm_comp_measurePreserving hf3.aestronglyMeasurable
      (measurePreserving_sub_right volume y)] at hb
    simpa only [Function.comp_def] using hb

theorem eLpNorm_convolution_le {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    eLpNorm (convolution κ f) 3 volume ≤ ENNReal.ofReal (∫ y, ‖κ y‖)*eLpNorm f 3 volume := by
  let u := convolution κ f
  have hu2 : MemLp u 2 volume := NewtonRegularizedL2Convolution.convolution_memLp_two hκ f hf hs
  have hu3 : MemLp u 3 volume := convolution_memLp_three hκ f hf hs
  have hf3 : MemLp f 3 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hb := norm_integral_convolution_mul_le hκ (dual_integrable hu2) (dual_memLp hu3) f hf hs
  have hc : (normThree u)^3 ≤ (∫ y, ‖κ y‖)*normThree f*(normThree u)^2 := by
    rw [normThree_cube hu3]
    change ‖∫ x, u x*dual u x‖ ≤ _ at hb
    simp_rw [mul_dual] at hb
    rw [Real.norm_of_nonneg (integral_nonneg fun x => pow_nonneg (norm_nonneg _) 3),
      dual_norm_toReal _ hu3.aestronglyMeasurable] at hb
    simpa only [normThree,mul_assoc] using hb
  have hn : normThree u ≤ (∫ y, ‖κ y‖)*normThree f := by
    by_cases hz : normThree u = 0
    · rw [hz]
      exact mul_nonneg (integral_nonneg fun y => norm_nonneg _) (normThree_nonneg f)
    · have hp : 0 < (normThree u)^2 := sq_pos_of_pos (lt_of_le_of_ne (normThree_nonneg _) (Ne.symm hz))
      apply (mul_le_mul_iff_of_pos_right hp).mp
      simpa only [pow_succ,pow_two,mul_assoc,mul_comm,mul_left_comm] using hc
  calc
    _ = ENNReal.ofReal (normThree u) := (ENNReal.ofReal_toReal hu3.ne).symm
    _ ≤ ENNReal.ofReal ((∫ y, ‖κ y‖)*normThree f) := ENNReal.ofReal_le_ofReal hn
    _ = _ := by rw [ENNReal.ofReal_mul (integral_nonneg fun y => norm_nonneg _),
        show ENNReal.ofReal (normThree f) = eLpNorm f 3 volume from ENNReal.ofReal_toReal hf3.ne]

end
end YangMillsUniqueness.Spatial.SignedKernelYoungThree
