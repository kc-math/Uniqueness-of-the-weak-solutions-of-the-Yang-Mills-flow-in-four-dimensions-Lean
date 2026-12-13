import YangMillsUniqueness.Spatial.LpMollification

/-!
# Actual L2 convolution with arbitrary compact continuous scalar kernels

The kernel may change sign. Averaged translations construct its L2
convolution with norm at most the kernel's L1 norm times the input norm.
Fubini identifies this class with the actual pointwise convolution.
This applies to differentiated smoothing kernels without a compact
support assumption on the original field.
-/

namespace YangMillsUniqueness.Spatial.KernelLpConvolution

noncomputable section
open MeasureTheory Geometry Set Filter LpMollification
open WeakCoulombAlignment
open scoped ENNReal Topology Convolution Pointwise
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def convolutionL2 (κ : Domain → ℝ) (q : Lp V 2 (volume : Measure Domain)) : Lp V 2 (volume : Measure Domain) :=
  ∫ y, κ y • translate q (-y)

theorem integrable_orbit {κ : Domain → ℝ} (hκ : Continuous κ) (hs : HasCompactSupport κ)
    (q : Lp V 2 (volume : Measure Domain)) :
    Integrable (fun y => κ y • translate q (-y)) volume :=
  (hκ.smul ((continuous_translate q).comp continuous_neg)).integrable_of_hasCompactSupport hs.smul_right

theorem norm_convolutionL2_le {κ : Domain → ℝ} (_hκ : Continuous κ) (_hs : HasCompactSupport κ)
    (q : Lp V 2 (volume : Measure Domain)) :
    ‖convolutionL2 κ q‖ ≤ (∫ y, ‖κ y‖)*‖q‖ := by
  unfold convolutionL2
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_smul, norm_translate]
  rw [integral_mul_const]

theorem integrable_raw_on_compact {κ : Domain → ℝ} (hκ : Continuous κ) (hsκ : HasCompactSupport κ)
    (q : Lp V 2 (volume : Measure Domain)) {s : Set Domain} (hs : IsCompact s) :
    Integrable (fun p : Domain × Domain => κ p.2 • q (p.1-p.2)) ((volume.restrict s).prod volume) := by
  let K : Set Domain := s-tsupport κ
  have hK : IsCompact K := by simpa only [K, sub_eq_add_neg] using hs.add hsκ.isCompact.neg
  have hqK : Integrable (K.indicator q) volume :=
    ((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
      |>.integrable_indicator hK.measurableSet
  have hi : Integrable (fun p : Domain × Domain => κ p.2 • K.indicator q (p.1-p.2)) (volume.prod volume) :=
    (hκ.integrable_of_hasCompactSupport hsκ).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hqK
  rw [Measure.restrict_prod_eq_prod_univ]
  apply hi.restrict.congr
  filter_upwards [self_mem_ae_restrict (hs.measurableSet.prod MeasurableSet.univ)] with p hp
  by_cases hk : κ p.2 = 0
  · simp only [hk, zero_smul]
  · rw [indicator_of_mem]
    exact Set.sub_mem_sub hp.1 (subset_tsupport _ hk)

variable [CompleteSpace V]

theorem setIntegral_convolutionL2 {κ : Domain → ℝ} (hκ : Continuous κ) (hsκ : HasCompactSupport κ)
    (q : Lp V 2 (volume : Measure Domain)) {s : Set Domain} (hs : IsCompact s) :
    (∫ x in s, convolutionL2 κ q x) =
      ∫ x in s, (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) x := by
  let L : Lp V 2 (volume : Measure Domain) →L[ℝ] V :=
    setIntegralL s hs.measurableSet hs.measure_lt_top.ne
  have hL (w : Lp V 2 (volume : Measure Domain)) : L w = ∫ x in s, w x :=
    setIntegralL_apply s hs.measurableSet hs.measure_lt_top.ne w
  calc
    _ = L (convolutionL2 κ q) := (hL _).symm
    _ = ∫ y, L (κ y • translate q (-y)) :=
      (L.integral_comp_comm (integrable_orbit hκ hsκ q)).symm
    _ = ∫ y, ∫ x in s, κ y • q (x-y) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [map_smul, hL, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (translate_ae q (-y))] with x hx
      rw [hx]
      congr 2
      abel
    _ = ∫ x in s, ∫ y, κ y • q (x-y) :=
      (integral_integral_swap (integrable_raw_on_compact hκ hsκ q hs)).symm
    _ = _ := by simp only [convolution_def, ContinuousLinearMap.lsmul_apply]

theorem convolutionL2_ae {κ : Domain → ℝ} (hκ : ContDiff ℝ 1 κ) (hsκ : HasCompactSupport κ)
    (q : Lp V 2 (volume : Measure Domain)) :
    convolutionL2 κ q =ᵐ[volume] κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q := by
  let f := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q
  have hf : Continuous f := (hsκ.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ
    ((Lp.memLp q).locallyIntegrable (by norm_num))).continuous
  have hi : LocallyIntegrable (fun x => convolutionL2 κ q x-f x) volume :=
    ((Lp.memLp (convolutionL2 κ q)).locallyIntegrable (by norm_num)).sub hf.locallyIntegrable
  rw [← sub_ae_eq_zero]
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hi
  intro s hs
  rw [integral_sub (((Lp.memLp (convolutionL2 κ q)).locallyIntegrable (by norm_num)).integrableOn_isCompact hs)
    (hf.continuousOn.integrableOn_compact hs), sub_eq_zero]
  exact setIntegral_convolutionL2 hκ.continuous hsκ q hs

theorem pointwise_memLp {κ : Domain → ℝ} (hκ : ContDiff ℝ 1 κ) (hsκ : HasCompactSupport κ)
    (q : Lp V 2 (volume : Measure Domain)) :
    MemLp (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) 2 volume :=
  (Lp.memLp (convolutionL2 κ q)).ae_eq (convolutionL2_ae hκ hsκ q)

end
end YangMillsUniqueness.Spatial.KernelLpConvolution
