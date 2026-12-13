import YangMillsUniqueness.Spatial.WeakDerivativeConvolution
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strong L12 convergence of averaged translations

The translations here are actual measure-preserving translations of L12
classes. A normalized smooth bump averages their continuous L12-valued
orbit, and the averages converge strongly to the original class as the
support radius tends to zero. No approximation/density premise is used.

A Fubini argument over compact spatial sets proves that these Bochner
averages have the actual smooth convolution as their a.e. representative.
The remaining ball-density step is inward dilation/localization, because
a general Sobolev field on a ball has no asserted global Sobolev extension.
-/

namespace YangMillsUniqueness.Spatial.BallBoundedPotentialMollification

noncomputable section
open MeasureTheory Geometry Filter Set
open WeakCoulombAlignment
open scoped ENNReal Topology Convolution Pointwise
set_option maxSynthPendingDepth 2

local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12/11) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (11 : ℝ≥0∞) ≠ 0))
    (Or.inl (by norm_num : (11 : ℝ≥0∞) ≠ ∞))]
  norm_num⟩
local instance : ENNReal.HolderConjugate (12/11) 12 := ⟨by
  rw [ENNReal.inv_div (Or.inl (by norm_num : (11 : ℝ≥0∞) ≠ ∞))
    (Or.inl (by norm_num : (11 : ℝ≥0∞) ≠ 0)), div_eq_mul_inv, inv_one]
  calc
    11 * (12 : ℝ≥0∞)⁻¹ + 12⁻¹ = (11+1) * (12 : ℝ≥0∞)⁻¹ := by rw [add_mul, one_mul]
    _ = 1 := by
      norm_num
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
local instance : Fact ((12 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

variable {V : Type*} [NormedAddCommGroup V]

/-- Translation by `y`, represented by `x ↦ q (y+x)`. -/
def translate (q : Lp V 12 (volume : Measure Domain)) (y : Domain) :
    Lp V 12 (volume : Measure Domain) := DomAddAct.mk y +ᵥ q

theorem translate_ae (q : Lp V 12 (volume : Measure Domain)) (y : Domain) :
    translate q y =ᵐ[volume] fun x => q (y + x) :=
  DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk y) q

@[simp] theorem norm_translate (q : Lp V 12 (volume : Measure Domain)) (y : Domain) :
    ‖translate q y‖ = ‖q‖ := DomAddAct.norm_vadd_Lp _ _

@[simp] theorem translate_zero (q : Lp V 12 (volume : Measure Domain)) :
    translate q 0 = q := by simp [translate]

theorem continuous_translate (q : Lp V 12 (volume : Measure Domain)) :
    Continuous (translate q) := DomAddAct.continuous_mk.vadd continuous_const

variable [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem translate_add (q w : Lp V 12 (volume : Measure Domain)) (y : Domain) :
    translate (q+w) y = translate q y + translate w y :=
  DomAddAct.vadd_Lp_add (DomAddAct.mk y) q w

theorem translate_smul (s : ℝ) (q : Lp V 12 (volume : Measure Domain)) (y : Domain) :
    translate (s • q) y = s • translate q y :=
  (Lp.compMeasurePreservingₗ ℝ (fun x : Domain => y + x) (measurePreserving_add_left volume y)).map_smul s q

/-- The actual Bochner L12 average of translations with a normalized bump. -/
def average (φ : ContDiffBump (0 : Domain)) (q : Lp V 12 (volume : Measure Domain)) :
    Lp V 12 (volume : Measure Domain) :=
  (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] translate q) 0

theorem average_eq_integral (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) :
    average φ q = ∫ y, φ.normed volume y • translate q (-y) := by
  simp only [average, convolution_def, ContinuousLinearMap.lsmul_apply, zero_sub]

theorem integrable_average (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) :
    Integrable (fun y => φ.normed volume y • translate q (-y)) volume := by
  have hm : Continuous (fun y => φ.normed volume y • translate q (-y)) :=
    φ.continuous_normed.smul ((continuous_translate q).comp continuous_neg)
  apply hm.integrable_of_hasCompactSupport
  exact φ.hasCompactSupport_normed.smul_right

/-- The normalized averaging map is a contraction at the origin. -/
theorem norm_average_le (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) : ‖average φ q‖ ≤ ‖q‖ := by
  rw [average_eq_integral]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_smul, norm_translate, Real.norm_of_nonneg (φ.nonneg_normed _)]
  rw [integral_mul_const, φ.integral_normed, one_mul]

theorem average_add (φ : ContDiffBump (0 : Domain))
    (q w : Lp V 12 (volume : Measure Domain)) : average φ (q+w) = average φ q + average φ w := by
  simp only [average_eq_integral, translate_add, smul_add]
  exact integral_add (integrable_average φ q) (integrable_average φ w)

theorem average_smul (φ : ContDiffBump (0 : Domain)) (s : ℝ)
    (q : Lp V 12 (volume : Measure Domain)) : average φ (s • q) = s • average φ q := by
  simp only [average_eq_integral, translate_smul]
  simp_rw [smul_comm (φ.normed volume _) s]
  exact integral_smul s _

def averageLinear (φ : ContDiffBump (0 : Domain)) :
    Lp V 12 (volume : Measure Domain) →ₗ[ℝ] Lp V 12 (volume : Measure Domain) where
  toFun := average φ
  map_add' := average_add φ
  map_smul' s q := by simpa only [RingHom.id_apply] using average_smul φ s q

/-- Averaging is an actual continuous linear contraction on L12. -/
def averageL (φ : ContDiffBump (0 : Domain)) :
    Lp V 12 (volume : Measure Domain) →L[ℝ] Lp V 12 (volume : Measure Domain) :=
  (averageLinear φ).mkContinuous 1 (fun q => by
    change ‖average φ q‖ ≤ 1 * ‖q‖
    simpa only [one_mul] using norm_average_le φ q)

@[simp] theorem averageL_apply (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) : averageL φ q = average φ q := rfl

theorem norm_averageL_le (φ : ContDiffBump (0 : Domain)) : ‖averageL (V := V) φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun q => by simpa only [averageL_apply,one_mul] using norm_average_le φ q)

variable [CompleteSpace V]

/-- Strong L12 convergence follows from the proved continuity of actual
translations and the normalized approximate identity theorem. -/
theorem average_tendsto {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : Domain)}
    (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    (q : Lp V 12 (volume : Measure Domain)) :
    Tendsto (fun n => average (φ n) q) l (𝓝 q) := by
  simpa only [average, translate_zero] using
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      hφ (continuous_translate q) (0 : Domain)

/-- Integration over a finite-measure set is an actual continuous linear
functional on L12, constructed by pairing with its scalar indicator. -/
def setIntegralL (s : Set Domain) (hs : MeasurableSet s) (hm : volume s ≠ ∞) :
    Lp V 12 (volume : Measure Domain) →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume (12 / 11) 12 (indicatorConstLp (12 / 11) hs hm (1 : ℝ))

theorem setIntegralL_apply (s : Set Domain) (hs : MeasurableSet s) (hm : volume s ≠ ∞)
    (q : Lp V 12 (volume : Measure Domain)) :
    setIntegralL s hs hm q = ∫ x in s, q x := by
  rw [setIntegralL, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := (12 / 11 : ℝ≥0∞)) (hs := hs)
    (hμs := hm) (c := (1 : ℝ))] with x hx
  rw [ContinuousLinearMap.lsmul_apply, hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

omit [CompleteSpace V] in
/-- The pointwise convolution integrand is integrable over a compact
spatial set times all translation parameters. Local integrability of the
raw L12 representative suffices. -/
theorem integrable_raw_on_compact (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) {s : Set Domain} (hs : IsCompact s) :
    Integrable (fun p : Domain × Domain => φ.normed volume p.2 • q (p.1 - p.2))
      ((volume.restrict s).prod volume) := by
  let K : Set Domain := s - tsupport (φ.normed volume)
  have hK : IsCompact K := by
    simpa only [K, sub_eq_add_neg] using hs.add φ.hasCompactSupport_normed.isCompact.neg
  have hqK : Integrable (K.indicator q) volume :=
    ((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
      |>.integrable_indicator hK.measurableSet
  have hi : Integrable (fun p : Domain × Domain =>
      φ.normed volume p.2 • K.indicator q (p.1 - p.2)) (volume.prod volume) :=
    (φ.integrable_normed (μ := volume)).convolution_integrand
      (ContinuousLinearMap.lsmul ℝ ℝ) hqK
  rw [Measure.restrict_prod_eq_prod_univ]
  apply hi.restrict.congr
  filter_upwards [self_mem_ae_restrict (hs.measurableSet.prod MeasurableSet.univ)] with p hp
  by_cases hk : φ.normed volume p.2 = 0
  · simp only [hk, zero_smul]
  · rw [Set.indicator_of_mem]
    exact Set.sub_mem_sub hp.1 (subset_tsupport _ hk)

/-- Fubini identifies compact-set integrals of the averaged L12 class and
the pointwise scalar convolution. -/
theorem setIntegral_average_eq_pointwise (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) {s : Set Domain} (hs : IsCompact s) :
    (∫ x in s, average φ q x) =
      ∫ x in s, (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) x := by
  let L : Lp V 12 (volume : Measure Domain) →L[ℝ] V :=
    setIntegralL s hs.measurableSet hs.measure_lt_top.ne
  have hL (w : Lp V 12 (volume : Measure Domain)) : L w = ∫ x in s, w x :=
    setIntegralL_apply s hs.measurableSet hs.measure_lt_top.ne w
  calc
    _ = L (average φ q) := (hL _).symm
    _ = ∫ y, L (φ.normed volume y • translate q (-y)) := by
      rw [average_eq_integral, ← L.integral_comp_comm (integrable_average φ q)]
    _ = ∫ y, ∫ x in s, φ.normed volume y • q (x - y) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [map_smul, hL, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (translate_ae q (-y))] with x hx
      rw [hx]
      congr 2
      abel
    _ = ∫ x in s, ∫ y, φ.normed volume y • q (x - y) :=
      (integral_integral_swap (integrable_raw_on_compact φ q hs)).symm
    _ = _ := by simp only [convolution_def, ContinuousLinearMap.lsmul_apply]

/-- The Bochner L12 average has the actual smooth convolution as an a.e.
representative. This closes the quotient-representative identification. -/
theorem average_ae_pointwise (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) :
    average φ q =ᵐ[volume]
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) := by
  let f : Domain → V := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q
  have hf : Continuous f :=
    (φ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (n := 1))
      ((Lp.memLp q).locallyIntegrable (by norm_num))).continuous
  have hi : LocallyIntegrable (fun x => average φ q x - f x) volume :=
    ((Lp.memLp (average φ q)).locallyIntegrable (by norm_num)).sub hf.locallyIntegrable
  rw [← sub_ae_eq_zero]
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hi
  intro s hs
  rw [integral_sub
    (((Lp.memLp (average φ q)).locallyIntegrable (by norm_num)).integrableOn_isCompact hs)
    (hf.continuousOn.integrableOn_compact hs), sub_eq_zero]
  exact setIntegral_average_eq_pointwise φ q hs

/-- In particular the genuine smooth convolution belongs to L12. -/
theorem pointwise_memLp (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) :
    MemLp (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) 12 volume :=
  (Lp.memLp (average φ q)).ae_eq (average_ae_pointwise φ q)

@[simp] theorem pointwise_toLp_eq_average (φ : ContDiffBump (0 : Domain))
    (q : Lp V 12 (volume : Measure Domain)) :
    (pointwise_memLp φ q).toLp
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) = average φ q := by
  apply Lp.ext
  exact (pointwise_memLp φ q).coeFn_toLp.trans (average_ae_pointwise φ q).symm

/-- Strong L12 convergence stated using the classes of the actual smooth
pointwise convolutions, not merely the Bochner average definition. -/
theorem pointwise_toLp_tendsto {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : Domain)}
    (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    (q : Lp V 12 (volume : Measure Domain)) :
    Tendsto (fun n => (pointwise_memLp (φ n) q).toLp
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q)) l (𝓝 q) := by
  simpa only [pointwise_toLp_eq_average] using average_tendsto hφ q


end
end YangMillsUniqueness.Spatial.BallBoundedPotentialMollification
