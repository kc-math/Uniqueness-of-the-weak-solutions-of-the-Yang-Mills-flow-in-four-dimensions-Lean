import YangMillsUniqueness.Spatial.WeakDerivativeConvolution
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strong L2 convergence of averaged translations

The translations here are actual measure-preserving translations of L2
classes. A normalized smooth bump averages their continuous L2-valued
orbit, and the averages converge strongly to the original class as the
support radius tends to zero. No approximation/density premise is used.

A Fubini argument over compact spatial sets proves that these Bochner
averages have the actual smooth convolution as their a.e. representative.
The remaining ball-density step is inward dilation/localization, because
a general Sobolev field on a ball has no asserted global Sobolev extension.
-/

namespace YangMillsUniqueness.Spatial.LpMollification

noncomputable section
open MeasureTheory Geometry Filter Set
open WeakCoulombAlignment
open scoped ENNReal Topology Convolution Pointwise
set_option maxSynthPendingDepth 2

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

variable {V : Type*} [NormedAddCommGroup V]

/-- Translation by `y`, represented by `x ↦ q (y+x)`. -/
def translate (q : Lp V 2 (volume : Measure Domain)) (y : Domain) :
    Lp V 2 (volume : Measure Domain) := DomAddAct.mk y +ᵥ q

theorem translate_ae (q : Lp V 2 (volume : Measure Domain)) (y : Domain) :
    translate q y =ᵐ[volume] fun x => q (y + x) :=
  DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk y) q

@[simp] theorem norm_translate (q : Lp V 2 (volume : Measure Domain)) (y : Domain) :
    ‖translate q y‖ = ‖q‖ := DomAddAct.norm_vadd_Lp _ _

@[simp] theorem translate_zero (q : Lp V 2 (volume : Measure Domain)) :
    translate q 0 = q := by simp [translate]

theorem continuous_translate (q : Lp V 2 (volume : Measure Domain)) :
    Continuous (translate q) := DomAddAct.continuous_mk.vadd continuous_const

variable [NormedSpace ℝ V]

/-- The actual Bochner L2 average of translations with a normalized bump. -/
def average (φ : ContDiffBump (0 : Domain)) (q : Lp V 2 (volume : Measure Domain)) :
    Lp V 2 (volume : Measure Domain) :=
  (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] translate q) 0

theorem average_eq_integral (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) :
    average φ q = ∫ y, φ.normed volume y • translate q (-y) := by
  simp only [average, convolution_def, ContinuousLinearMap.lsmul_apply, zero_sub]

theorem integrable_average (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) :
    Integrable (fun y => φ.normed volume y • translate q (-y)) volume := by
  have hm : Continuous (fun y => φ.normed volume y • translate q (-y)) :=
    φ.continuous_normed.smul ((continuous_translate q).comp continuous_neg)
  apply hm.integrable_of_hasCompactSupport
  exact φ.hasCompactSupport_normed.smul_right

/-- The normalized averaging map is a contraction at the origin. -/
theorem norm_average_le (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) : ‖average φ q‖ ≤ ‖q‖ := by
  rw [average_eq_integral]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_smul, norm_translate, Real.norm_of_nonneg (φ.nonneg_normed _)]
  rw [integral_mul_const, φ.integral_normed, one_mul]

variable [CompleteSpace V]

/-- Strong L2 convergence follows from the proved continuity of actual
translations and the normalized approximate identity theorem. -/
theorem average_tendsto {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : Domain)}
    (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    (q : Lp V 2 (volume : Measure Domain)) :
    Tendsto (fun n => average (φ n) q) l (𝓝 q) := by
  simpa only [average, translate_zero] using
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      hφ (continuous_translate q) (0 : Domain)

/-- Integration over a finite-measure set is an actual continuous linear
functional on L2, constructed by pairing with its scalar indicator. -/
def setIntegralL (s : Set Domain) (hs : MeasurableSet s) (hm : volume s ≠ ∞) :
    Lp V 2 (volume : Measure Domain) →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume 2 2 (indicatorConstLp 2 hs hm (1 : ℝ))

theorem setIntegralL_apply (s : Set Domain) (hs : MeasurableSet s) (hm : volume s ≠ ∞)
    (q : Lp V 2 (volume : Measure Domain)) :
    setIntegralL s hs hm q = ∫ x in s, q x := by
  rw [setIntegralL, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs)
    (hμs := hm) (c := (1 : ℝ))] with x hx
  rw [ContinuousLinearMap.lsmul_apply, hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

omit [CompleteSpace V] in
/-- The pointwise convolution integrand is integrable over a compact
spatial set times all translation parameters. Local integrability of the
raw L2 representative suffices. -/
theorem integrable_raw_on_compact (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) {s : Set Domain} (hs : IsCompact s) :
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

/-- Fubini identifies compact-set integrals of the averaged L2 class and
the pointwise scalar convolution. -/
theorem setIntegral_average_eq_pointwise (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) {s : Set Domain} (hs : IsCompact s) :
    (∫ x in s, average φ q x) =
      ∫ x in s, (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) x := by
  let L : Lp V 2 (volume : Measure Domain) →L[ℝ] V :=
    setIntegralL s hs.measurableSet hs.measure_lt_top.ne
  have hL (w : Lp V 2 (volume : Measure Domain)) : L w = ∫ x in s, w x :=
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

/-- The Bochner L2 average has the actual smooth convolution as an a.e.
representative. This closes the quotient-representative identification. -/
theorem average_ae_pointwise (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) :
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

/-- In particular the genuine smooth convolution belongs to L2. -/
theorem pointwise_memLp (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) :
    MemLp (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) 2 volume :=
  (Lp.memLp (average φ q)).ae_eq (average_ae_pointwise φ q)

@[simp] theorem pointwise_toLp_eq_average (φ : ContDiffBump (0 : Domain))
    (q : Lp V 2 (volume : Measure Domain)) :
    (pointwise_memLp φ q).toLp
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) = average φ q := by
  apply Lp.ext
  exact (pointwise_memLp φ q).coeFn_toLp.trans (average_ae_pointwise φ q).symm

/-- Strong L2 convergence stated using the classes of the actual smooth
pointwise convolutions, not merely the Bochner average definition. -/
theorem pointwise_toLp_tendsto {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : Domain)}
    (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    (q : Lp V 2 (volume : Measure Domain)) :
    Tendsto (fun n => (pointwise_memLp (φ n) q).toLp
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q)) l (𝓝 q) := by
  simpa only [pointwise_toLp_eq_average] using average_tendsto hφ q

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
/-- The gradient average represents the actual coordinate derivative of
the smoothed matrix field, for a genuine global weak Sobolev pair. -/
theorem average_gradient_ae {rank : ℕ} (φ : ContDiffBump (0 : Domain))
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient univ q D) :
    average φ D =ᵐ[volume] fun x => WithLp.toLp 2 (fun i : Fin 4 =>
      fderiv ℝ (WeakDerivativeConvolution.smooth (φ.normed volume) q) x
        (EuclideanSpace.single i 1)) := by
  filter_upwards [average_ae_pointwise φ D] with x hx
  rw [hx]
  apply PiLp.ext
  intro i
  change ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) x) i =
    fderiv ℝ (WeakDerivativeConvolution.smooth (φ.normed volume) q) x
      (EuclideanSpace.single i 1)
  rw [WeakDerivativeConvolution.fderiv_smooth_coordinate_of_memLp
    φ.contDiff_normed φ.hasCompactSupport_normed (Lp.memLp q) hweak,
    convolution_eq_swap]
  have hi : Integrable (fun y => φ.normed volume (x - y) • D y) volume :=
    φ.hasCompactSupport_normed.convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
      ((Lp.memLp D).locallyIntegrable (by norm_num)) φ.continuous_normed x
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).integral_comp_comm hi).symm

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
/-- Genuine global W1,2 smoothing: smooth representatives, their actual
coordinate gradients, and strong L2 convergence of both fields are all
constructed from the weak-gradient identity and shrinking normalized bumps.
The analogous theorem for a ball still requires inward dilation or an
extension across its boundary. -/
theorem global_weakSobolev_smoothing {rank : ℕ} {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : Domain)}
    (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient univ q D) :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞)
      (WeakDerivativeConvolution.smooth ((φ n).normed volume) q)) ∧
    (∀ n, average (φ n) q =ᵐ[volume]
      WeakDerivativeConvolution.smooth ((φ n).normed volume) q) ∧
    (∀ n, average (φ n) D =ᵐ[volume] fun x => WithLp.toLp 2 (fun i : Fin 4 =>
      fderiv ℝ (WeakDerivativeConvolution.smooth ((φ n).normed volume) q) x
        (EuclideanSpace.single i 1))) ∧
    Tendsto (fun n => average (φ n) q) l (𝓝 q) ∧
    Tendsto (fun n => average (φ n) D) l (𝓝 D) := by
  refine ⟨fun n => WeakDerivativeConvolution.contDiff_smooth
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed
      ((Lp.memLp q).locallyIntegrable (by norm_num)), ?_,
    fun n => average_gradient_ae (φ n) q D hweak, average_tendsto hφ q, average_tendsto hφ D⟩
  intro n
  rw [WeakDerivativeConvolution.smooth_eq_convolution]
  exact average_ae_pointwise (φ n) q

/-- An explicit normalized-bump family with outer radius `1/(n+1)`. -/
def shrinkingBump (n : ℕ) : ContDiffBump (0 : Domain) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
theorem shrinkingBump_radius_tendsto :
    Tendsto (fun n => (shrinkingBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
/-- Constructed smooth approximation of every actual global L2 weak
Sobolev pair. No sequence, density, regularity, or derivative formula is
assumed in this existence conclusion. -/
theorem exists_global_smooth_approximation {rank : ℕ}
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient univ q D) :
    ∃ (f : ℕ → Domain → MatrixFiber rank)
      (qₙ : ℕ → Lp (MatrixFiber rank) 2 (volume : Measure Domain))
      (Dₙ : ℕ → Lp (CoefficientFiber rank) 2 (volume : Measure Domain)),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ n, qₙ n =ᵐ[volume] f n) ∧
      (∀ n, Dₙ n =ᵐ[volume] fun x => WithLp.toLp 2 (fun i : Fin 4 =>
        fderiv ℝ (f n) x (EuclideanSpace.single i 1))) ∧
      Tendsto qₙ atTop (𝓝 q) ∧ Tendsto Dₙ atTop (𝓝 D) := by
  exact ⟨fun n => WeakDerivativeConvolution.smooth ((shrinkingBump n).normed volume) q,
    fun n => average (shrinkingBump n) q, fun n => average (shrinkingBump n) D,
    global_weakSobolev_smoothing shrinkingBump_radius_tendsto q D hweak⟩

end
end YangMillsUniqueness.Spatial.LpMollification
