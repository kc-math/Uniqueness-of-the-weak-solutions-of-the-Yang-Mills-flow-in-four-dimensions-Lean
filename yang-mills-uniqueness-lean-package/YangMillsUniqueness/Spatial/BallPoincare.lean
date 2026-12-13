import YangMillsUniqueness.Spatial.WeakSobolevNeumann
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Genuine smooth Poincare inequality on Euclidean balls

The ordinary-mean L2 estimate is proved using the actual Frechet derivative,
segment integration, affine Haar change of variables, and Fubini. It is not
assumed as an analytic contract. In four dimensions the squared constant is
`64 * r^2`. This smooth theorem alone does not give density of smooth fields
in the distributional Sobolev graph, or critical mean-zero L4 membership.

The generic proof is extracted from the user's approximate Yang--Mills
project, `ShortSpatialPoincare.lean`, with only its necessary variance and
Cauchy--Schwarz lemmas from `ShortOscillation.lean` and
`ShortWeightedMean.lean`. Exact source paths/hashes are recorded separately;
there are no mutable imports from that project or approximate-flow premises.
-/

namespace YangMillsUniqueness.Spatial.BallPoincare

open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped ContDiff Pointwise ENNReal Topology

noncomputable section
set_option maxSynthPendingDepth 2

section Mean
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Ordinary average of a field with respect to a finite measure. -/
def mean (μ : Measure Ω) (u : Ω → H) : H :=
  (μ.real univ)⁻¹ • ∫ z, u z ∂μ

/-- Exact squared-error decomposition. In particular, the ordinary
mean minimizes the squared distance to constants. -/
theorem integral_sq_sub_eq (hμ : 0 < μ.real univ)
    {u : Ω → H} (hu : MemLp u 2 μ) (c : H) :
    (∫ z, ‖u z - c‖ ^ 2 ∂μ) =
      (∫ z, ‖u z - mean μ u‖ ^ 2 ∂μ) + μ.real univ * ‖mean μ u - c‖ ^ 2 := by
  let a := mean μ u
  let f : Ω → H := fun z => u z - a
  have hf : MemLp f 2 μ := hu.sub (memLp_const a)
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hzero : (∫ z, f z ∂μ) = 0 := by
    change (∫ z, u z - a ∂μ) = 0
    rw [integral_sub (hu.integrable (by norm_num)) (integrable_const a), integral_const]
    simp [a, mean, smul_smul, hμ.ne']
  have hinner : (∫ z, inner ℝ (a - c) (f z) ∂μ) = 0 := by
    rw [integral_inner hfi, hzero, inner_zero_right]
  have hsq := hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hlin : Integrable (fun z => 2 * inner ℝ (a - c) (f z)) μ :=
    (hfi.const_inner (a - c)).const_mul (2 : ℝ)
  calc
    _ = ∫ z, ‖f z‖ ^ 2 + 2 * inner ℝ (a - c) (f z) + ‖a - c‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [show u z - c = f z + (a - c) by simp [f]]
      rw [norm_add_sq_real, real_inner_comm (f z)]
    _ = (∫ z, ‖f z‖ ^ 2 ∂μ) + μ.real univ * ‖a - c‖ ^ 2 := by
      have hsum : Integrable (fun z => ‖f z‖ ^ 2 + 2 * inner ℝ (a - c) (f z)) μ := hsq.add hlin
      rw [integral_add hsum (integrable_const (‖a - c‖ ^ 2)), integral_add hsq hlin,
        integral_const_mul, hinner, mul_zero, add_zero, integral_const]
      rfl


end Mean

section Cauchy
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [NormedSpace ℝ H] in
/-- The squared L¹ norm is bounded by volume times squared L² norm. -/
theorem sq_integral_norm_le {f : Ω → H} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hp : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]
    norm_num
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun _ : Ω => zero_le_one (α := ℝ))
    (by simpa using hf.norm)
    (by simpa using (memLp_const (μ := μ) (p := 2) (1 : ℝ)))
  simp only [mul_one, Real.rpow_two, integral_const, one_pow, smul_eq_mul, one_div] at hc
  have hsq : (∫ x, ‖f x‖ ∂μ) ^ 2 ≤
      ((∫ x, ‖f x‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹) * μ.real univ ^ ((2 : ℝ)⁻¹)) ^ 2 :=
    pow_le_pow_left₀ (integral_nonneg fun x => norm_nonneg (f x)) hc 2
  simp only [← one_div (2 : ℝ)] at hsq
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg), mul_comm] at hsq
  exact hsq

/-- The Bochner integral version of the same estimate. -/
theorem norm_integral_sq_le {f : Ω → H} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans
    (sq_integral_norm_le hf)


end Cauchy

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The squared endpoint difference is controlled by the length of the
interval times the integral of the squared derivative. -/
theorem norm_sub_sq_le_of_hasDerivAt {f v : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * ∫ t in Ioc a b, ‖v t‖ ^ 2 := by
  have hv2 : MemLp v 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm
      (hv.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable).mpr
      ((hv.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [uIcc_of_le hab]) (hv.intervalIntegrable_of_Icc hab) (f := f) (f' := v)
  rw [intervalIntegral.integral_of_le hab] at hFTC
  have hvol : (volume.restrict (Ioc a b)).real univ = b - a := by
    simp [measureReal_def, Real.volume_Ioc, sub_nonneg.mpr hab]
  rw [← hFTC, ← hvol]
  exact norm_integral_sq_le hv2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def halfPath (x y : X) (t : ℝ) : X :=
  x + t • ((2 : ℝ)⁻¹ • (y - x))

private theorem halfPath_eq (x y : X) (t : ℝ) :
    halfPath x y t = (1 - t / 2) • x + (t / 2) • y := by
  unfold halfPath
  module

private theorem halfPath_mem {S : Set X} (hS : Convex ℝ S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    halfPath x y t ∈ S := by
  rw [halfPath_eq]
  exact hS hx hy (by linarith [ht.2]) (by linarith [ht.1]) (by ring)

private theorem halfPath_one_comm (x y : X) : halfPath x y 1 = halfPath y x 1 := by
  rw [halfPath_eq, halfPath_eq]
  module

private theorem continuous_halfPath : Continuous (fun z : (X × X) × ℝ =>
    halfPath z.1.1 z.1.2 z.2) := by
  unfold halfPath
  fun_prop

private theorem halfPath_sq_le {f : X → H} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {x y : X} {r : ℝ}
    (hxy : ‖y - x‖ ≤ 2 * r)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, halfPath x y t ∈ U) :
    ‖f (halfPath x y 1) - f x‖ ^ 2 ≤
      r ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (halfPath x y t)‖ ^ 2 := by
  let d := (2 : ℝ)⁻¹ • (y - x)
  let u := fun t => f (halfPath x y t)
  let v := fun t => fderiv ℝ f (halfPath x y t) d
  have hcontPath : Continuous (halfPath x y) := by unfold halfPath; fun_prop
  have hdf := (hf.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  have hv : ContinuousOn v (Icc (0 : ℝ) 1) :=
    (hdf.comp hcontPath.continuousOn hpath).clm_apply continuousOn_const
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt u (v t) t := by
    have hpath' : HasDerivAt (halfPath x y) d t := by
      change HasDerivAt (fun s : ℝ => x + s • d) d t
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    exact (((hf (halfPath x y t) (hpath t ht)).differentiableWithinAt (by simp)).differentiableAt
      (hU.mem_nhds (hpath t ht))).hasFDerivAt.comp_hasDerivAt t hpath'
  have hmain := norm_sub_sq_le_of_hasDerivAt (zero_le_one (α := ℝ)) hv hd
  have hzero : halfPath x y 0 = x := by simp [halfPath]
  change ‖f (halfPath x y 1) - f (halfPath x y 0)‖ ^ 2 ≤ _ at hmain
  simp only [hzero, sub_zero, one_mul] at hmain
  apply hmain.trans
  rw [← integral_const_mul]
  have hI := Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)
  refine integral_mono_ae ((hv.norm.pow 2).integrableOn_Icc.mono_set hI)
    ((((hdf.comp hcontPath.continuousOn hpath).norm.pow 2).integrableOn_Icc.mono_set hI).const_mul _)
    ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
  change ‖fderiv ℝ f (halfPath x y t) d‖ ^ 2 ≤ r ^ 2 * ‖fderiv ℝ f (halfPath x y t)‖ ^ 2
  have hd' : ‖d‖ ≤ r := by
    dsimp [d]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
    linarith
  have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (halfPath x y t)) d).trans
    (mul_le_mul_of_nonneg_left hd' (norm_nonneg _))
  simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (norm_nonneg _) h 2

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsAddHaarMeasure μ]

private theorem halfPath_integral_le {S : Set X} (hS : Convex ℝ S) {g : X → ℝ}
    (hg : IntegrableOn g S μ) (hg₀ : ∀ x, 0 ≤ g x)
    {y : X} (hy : y ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x in S, g (halfPath x y t) ∂μ) ≤
      2 ^ Module.finrank ℝ X * ∫ x in S, g x ∂μ := by
  let a : ℝ := 1 - t / 2
  let b := (t / 2) • y
  have ha : 0 < a := by dsimp [a]; linarith [ht.2]
  have hsub : (fun z => z + b) '' (a • S) ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hz
    change a • x + b ∈ S
    rw [show a • x + b = halfPath x y t from (halfPath_eq x y t).symm]
    exact halfPath_mem hS hx hy ht
  have hscale : (a ^ Module.finrank ℝ X)⁻¹ ≤ 2 ^ Module.finrank ℝ X := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ha.le) (by
      apply (inv_le_iff_one_le_mul₀ ha).mpr
      dsimp [a]
      linarith [ht.2]) _
  simp_rw [halfPath_eq]
  change (∫ x in S, g (a • x + b) ∂μ) ≤ _
  rw [Measure.setIntegral_comp_smul_of_pos μ (fun x => g (x + b)) S ha]
  rw [← (measurePreserving_add_right μ b).setIntegral_image_emb
    (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding g (a • S)]
  simp only [smul_eq_mul]
  exact mul_le_mul hscale (setIntegral_mono_set hg (Eventually.of_forall hg₀) hsub.eventuallyLE)
    (integral_nonneg hg₀) (by positivity)

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem norm_add_sq_le_two (x y : H) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (x + y)) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

omit [BorelSpace X] in
private theorem ball_measure_ne_top (x₀ : X) (r : ℝ) : μ (ball x₀ r) ≠ ⊤ :=
  ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x₀ r).measure_lt_top).ne

omit [BorelSpace X] in
private theorem real_ball_pos (x₀ : X) {r : ℝ} (hr : 0 < r) :
    0 < (μ.restrict (ball x₀ r)).real univ := by
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos μ ⟨x₀, mem_ball_self hr⟩).ne'
    (ball_measure_ne_top x₀ r)

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem ball_memLp_two {x₀ : X} {r : ℝ} {f : X → H}
    (hf : ContinuousOn f (closedBall x₀ r)) : MemLp f 2 (μ.restrict (ball x₀ r)) := by
  have hK := isCompact_closedBall x₀ r
  exact (memLp_two_iff_integrable_sq_norm
    ((ContinuousOn.integrableOn_compact hK hf).mono_set ball_subset_closedBall).aestronglyMeasurable).mpr
    ((ContinuousOn.integrableOn_compact hK (hf.norm.pow 2)).mono_set ball_subset_closedBall)

variable [InnerProductSpace ℝ H]

/-- The same-radius Poincaré inequality on a coordinate ball, with the
ordinary spatial mean as center and the actual spatial derivative. -/
theorem ball_poincare (x₀ : X) {r : ℝ} (hr : 0 < r) {U : Set X} (hU : IsOpen U)
    (hKU : closedBall x₀ r ⊆ U) {f : X → H} (hf : ContDiffOn ℝ 1 f U) :
    (∫ x in ball x₀ r, ‖f x - mean (μ.restrict (ball x₀ r)) f‖ ^ 2 ∂μ) ≤
      (4 * 2 ^ Module.finrank ℝ X) * r ^ 2 *
        ∫ x in ball x₀ r, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  let B := ball x₀ r
  let K := closedBall x₀ r
  let ν := μ.restrict B
  let τ := volume.restrict (Ioc (0 : ℝ) 1)
  let g := fun x => ‖fderiv ℝ f x‖ ^ 2
  let G := fun x y t => g (halfPath x y t)
  let V := ν.real univ
  let D := ∫ x, g x ∂ν
  let P : ℝ := 2 ^ Module.finrank ℝ X
  have hBK : B ⊆ K := ball_subset_closedBall
  have hK : IsCompact K := isCompact_closedBall _ _
  have hBc : Convex ℝ B := convex_ball _ _
  have hKc : Convex ℝ K := convex_closedBall _ _
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (ball_measure_ne_top x₀ r)
  have hV : 0 < V := real_ball_pos x₀ hr
  have hτ : τ.real univ = 1 := by
    simp [τ, measureReal_def, Real.volume_Ioc]
  have hgU : ContinuousOn g U := ((hf.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.norm).pow 2
  have hgν : Integrable g ν := (ContinuousOn.integrableOn_compact hK (hgU.mono hKU)).mono_set hBK
  have hG : Integrable (fun z : X × (X × ℝ) => G z.2.1 z.1 z.2.2) (ν.prod (ν.prod τ)) := by
    dsimp only [ν, τ]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    apply (ContinuousOn.integrableOn_compact (hK.prod (hK.prod isCompact_Icc)) ?_).mono_set
      (Set.prod_mono hBK (Set.prod_mono hBK Ioc_subset_Icc_self))
    have hp : Continuous (fun z : X × (X × ℝ) => halfPath z.2.1 z.1 z.2.2) := by
      unfold halfPath
      fun_prop
    exact hgU.comp hp.continuousOn
      (fun _ hz => hKU (halfPath_mem hKc hz.2.1 hz.1 hz.2.2))
  have hinner : Integrable (fun xy : X × X => ∫ t, G xy.1 xy.2 t ∂τ) (ν.prod ν) := by
    have hG' : Integrable (fun z : (X × X) × ℝ => G z.1.1 z.1.2 z.2)
        ((ν.prod ν).prod τ) := by
      dsimp only [ν, τ]
      rw [Measure.prod_restrict, Measure.prod_restrict]
      apply (ContinuousOn.integrableOn_compact ((hK.prod hK).prod isCompact_Icc) ?_).mono_set
        (Set.prod_mono (Set.prod_mono hBK hBK) Ioc_subset_Icc_self)
      exact hgU.comp continuous_halfPath.continuousOn
        (fun _ hz => hKU (halfPath_mem hKc hz.1.1 hz.1.2 hz.2))
    exact hG'.integral_prod_left
  have hhalf : (∫ y, ∫ x, ∫ t, G x y t ∂τ ∂ν ∂ν) ≤ V * (P * D) := by
    rw [← show (∫ _ : X, P * D ∂ν) = V * (P * D) by
      rw [integral_const]; rfl]
    apply integral_mono_ae hinner.swap.integral_prod_left (integrable_const _)
    filter_upwards [hG.prod_right_ae, self_mem_ae_restrict measurableSet_ball] with y hy hyB
    change (∫ x, ∫ t, G x y t ∂τ ∂ν) ≤ P * D
    rw [integral_integral_swap (f := fun x t => G x y t) hy]
    rw [← show (∫ _ : ℝ, P * D ∂τ) = P * D by rw [integral_const, hτ, one_smul]]
    apply integral_mono_ae hy.integral_prod_right (integrable_const _)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact halfPath_integral_le hBc hgν (fun _ => sq_nonneg _) hyB (Ioc_subset_Icc_self ht)
  have hswap : (∫ x, ∫ y, ∫ t, G x y t ∂τ ∂ν ∂ν) =
      ∫ y, ∫ x, ∫ t, G x y t ∂τ ∂ν ∂ν :=
    integral_integral_swap hinner
  have hf2 : MemLp f 2 ν := ball_memLp_two (hf.continuousOn.mono hKU)
  have hfxy : Integrable (fun z : X × X => ‖f z.1 - f z.2‖ ^ 2) (ν.prod ν) := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    apply (ContinuousOn.integrableOn_compact (hK.prod hK) ?_).mono_set (Set.prod_mono hBK hBK)
    have hfK := hf.continuousOn.mono hKU
    exact ((hfK.comp continuous_fst.continuousOn (fun _ hz => hz.1)).sub
      (hfK.comp continuous_snd.continuousOn (fun _ hz => hz.2))).norm.pow 2
  have hpair (x y : X) (hx : x ∈ B) (hy : y ∈ B) :
      ‖f x - f y‖ ^ 2 ≤ 2 * r ^ 2 *
        ((∫ t, G x y t ∂τ) + (∫ t, G y x t ∂τ)) := by
    have hdist (x y : X) (hx : x ∈ B) (hy : y ∈ B) : ‖y - x‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      exact (dist_triangle_right y x x₀).trans (by
        have hx' := mem_ball.mp hx
        have hy' := mem_ball.mp hy
        linarith)
    have hx' := halfPath_sq_le hU hf (hdist x y hx hy)
      (fun t ht => hKU (hBK (halfPath_mem hBc hx hy ht)))
    have hy' := halfPath_sq_le hU hf (hdist y x hy hx)
      (fun t ht => hKU (hBK (halfPath_mem hBc hy hx ht)))
    rw [halfPath_one_comm y x] at hy'
    calc
      _ = ‖(f x - f (halfPath x y 1)) + (f (halfPath x y 1) - f y)‖ ^ 2 := by
        rw [sub_add_sub_cancel]
      _ ≤ 2 * (‖f x - f (halfPath x y 1)‖ ^ 2 +
          ‖f (halfPath x y 1) - f y‖ ^ 2) := norm_add_sq_le_two _ _
      _ ≤ _ := by
        rw [norm_sub_rev (f x)]
        change _ ≤ 2 * r ^ 2 * ((∫ t in Ioc (0 : ℝ) 1, g (halfPath x y t)) +
          (∫ t in Ioc (0 : ℝ) 1, g (halfPath y x t)))
        linarith
  have hint : (∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂ν ∂ν) ≤ 4 * r ^ 2 * (V * (P * D)) := by
    have hflip : Integrable (fun z : X × X => ∫ t, G z.2 z.1 t ∂τ) (ν.prod ν) := hinner.swap
    have hsum := (hinner.add hflip).const_mul (2 * r ^ 2)
    calc
      _ ≤ ∫ z : X × X, 2 * r ^ 2 *
          ((∫ t, G z.1 z.2 t ∂τ) + (∫ t, G z.2 z.1 t ∂τ)) ∂(ν.prod ν) := by
        rw [← integral_prod _ hfxy]
        refine integral_mono_ae hfxy hsum ?_
        rw [Measure.prod_restrict]
        filter_upwards [self_mem_ae_restrict (measurableSet_ball.prod measurableSet_ball)]
          with z hz
        exact hpair z.1 z.2 hz.1 hz.2
      _ ≤ _ := by
        rw [integral_const_mul, integral_add hinner hflip,
          integral_prod _ hinner, integral_prod _ hflip, hswap]
        nlinarith [mul_le_mul_of_nonneg_left hhalf (sq_nonneg r)]
  have hcenter : V * (∫ x, ‖f x - mean ν f‖ ^ 2 ∂ν) ≤
      ∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂ν ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      (((hf2.sub (memLp_const (mean ν f))).integrable_norm_pow (by norm_num)).const_mul V)
      hfxy.integral_prod_left
    filter_upwards with x
    change V * ‖f x - mean ν f‖ ^ 2 ≤ _
    simp_rw [norm_sub_rev (f x)]
    rw [integral_sq_sub_eq hV hf2 (f x)]
    have hnonneg : 0 ≤ ∫ z, ‖f z - mean ν f‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    exact le_add_of_nonneg_left hnonneg
  change (∫ x, ‖f x - mean ν f‖ ^ 2 ∂ν) ≤ (4 * P) * r ^ 2 * D
  apply le_of_mul_le_mul_left ?_ hV
  calc
    _ ≤ _ := hcenter.trans hint
    _ = V * ((4 * P) * r ^ 2 * D) := by ring




section Coordinates
open Geometry WeakCoulombAlignment

/-- The operator norm is bounded by the Hilbert sum of its coordinate values.
This elementary finite-dimensional lemma is extracted from
`ShortCylinderCampanato.lean`. -/
theorem opNorm_sq_le_orthonormal_sum {I V W : Type*} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (basis : OrthonormalBasis I ℝ V) (B : V →L[ℝ] W) :
    ‖B‖ ^ 2 ≤ ∑ l, ‖B (basis l)‖ ^ 2 := by
  let S := ∑ l, ‖B (basis l)‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have h : ‖B‖ ≤ Real.sqrt S := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    have hv : B v = ∑ l, basis.repr v l • B (basis l) := by
      conv_lhs => rw [← basis.sum_repr v, _root_.map_sum]
      simp only [map_smul]
    rw [hv]
    apply (norm_sum_le _ _).trans
    simp only [norm_smul]
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hS, ← basis.sum_sq_norm_inner_right v]
    simp only [OrthonormalBasis.repr_apply_apply]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (mul_comm _ _)
  simpa only [S, Real.sq_sqrt hS] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Actual directional derivatives in the Euclidean orthonormal frame. -/
def coordinateGradient {rank : ℕ} (f : Domain → MatrixFiber rank) (x : Domain) :
    CoefficientFiber rank :=
  WithLp.toLp 2 (fun i => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i))

theorem fderiv_norm_sq_le_coordinateGradient {rank : ℕ}
    (f : Domain → MatrixFiber rank) (x : Domain) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ ‖coordinateGradient f x‖ ^ 2 := by
  simpa only [coordinateGradient, PiLp.norm_sq_eq_of_L2, WithLp.toLp_ofLp] using
    opNorm_sq_le_orthonormal_sum (EuclideanSpace.basisFun (Fin 4) ℝ) (fderiv ℝ f x)

theorem continuous_coordinateGradient {rank : ℕ} {f : Domain → MatrixFiber rank}
    (hf : ContDiff ℝ 1 f) : Continuous (coordinateGradient f) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- An actual smooth matrix field satisfies same-radius mean Poincare on a
four-ball with the Hilbert norm of its genuine coordinate gradient. -/
theorem matrix_ball_poincare {rank : ℕ} (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f) :
    (∫ x in ball x₀ r, ‖f x - mean (volume.restrict (ball x₀ r)) f‖ ^ 2) ≤
      64 * r ^ 2 * ∫ x in ball x₀ r, ‖coordinateGradient f x‖ ^ 2 := by
  have h := ball_poincare (μ := volume) x₀ hr isOpen_univ (subset_univ _)
    hf.contDiffOn
  have hdim : Module.finrank ℝ Domain = 4 := finrank_euclideanSpace_fin
  rw [hdim] at h
  norm_num at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply integral_mono
  · exact ((hf.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r) |>.mono_set ball_subset_closedBall
  · exact ((continuous_coordinateGradient hf).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r) |>.mono_set ball_subset_closedBall
  · exact fun x => fderiv_norm_sq_le_coordinateGradient f x

private theorem norm_sq_eq_integral {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ν : Measure Ω}
    (q : Lp V 2 ν) : ‖q‖ ^ 2 = ∫ x, ‖q x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The smooth estimate in the exact L2 value/gradient spaces used by the
weak Neumann solver. No inequality or derivative-identification field is
assumed: the two a.e. equalities identify actual smooth representatives. -/
theorem smooth_meanZero_norm_le {rank : ℕ} (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ r)))
    (hq : q =ᵐ[domainMeasure (ball x₀ r)] f)
    (hD : D =ᵐ[domainMeasure (ball x₀ r)] coordinateGradient f)
    (hm : (∫ x, q x ∂domainMeasure (ball x₀ r)) = 0) :
    ‖q‖ ≤ 8 * r * ‖D‖ := by
  have hm' : mean (volume.restrict (ball x₀ r)) f = 0 := by
    change ((volume.restrict (ball x₀ r)).real univ)⁻¹ •
      (∫ x, f x ∂domainMeasure (ball x₀ r)) = 0
    rw [← integral_congr_ae hq, hm, smul_zero]
  have h := matrix_ball_poincare x₀ hr hf
  rw [hm'] at h
  simp only [sub_zero] at h
  have hval : (∫ x in ball x₀ r, ‖f x‖ ^ 2) = ‖q‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (hq.symm.mono (fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx))
  have hgrad : (∫ x in ball x₀ r, ‖coordinateGradient f x‖ ^ 2) = ‖D‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (hD.symm.mono (fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx))
  rw [hval, hgrad] at h
  nlinarith [norm_nonneg q, norm_nonneg D, mul_nonneg hr.le (norm_nonneg D)]

/-- Same-ball Poincare passes to actual strong L2 limits of smooth values
and their coordinate gradients. Existence of these approximants for every
weak Sobolev pair is the separate density theorem still needed. -/
theorem norm_le_of_smooth_approximation {rank : ℕ} (x₀ : Domain) {r : ℝ}
    (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ r)))
    (f : ℕ → Domain → MatrixFiber rank)
    (qₙ : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ r)))
    (Dₙ : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ r)))
    (hf : ∀ n, ContDiff ℝ 1 (f n))
    (hq : ∀ n, qₙ n =ᵐ[domainMeasure (ball x₀ r)] f n)
    (hD : ∀ n, Dₙ n =ᵐ[domainMeasure (ball x₀ r)] coordinateGradient (f n))
    (hm : ∀ n, (∫ x, qₙ n x ∂domainMeasure (ball x₀ r)) = 0)
    (hqlim : Tendsto qₙ atTop (𝓝 q)) (hDlim : Tendsto Dₙ atTop (𝓝 D)) :
    ‖q‖ ≤ 8 * r * ‖D‖ := by
  exact le_of_tendsto_of_tendsto hqlim.norm (hDlim.norm.const_mul (8 * r))
    (Eventually.of_forall (fun n =>
      smooth_meanZero_norm_le x₀ hr (hf n) (qₙ n) (Dₙ n) (hq n) (hD n) (hm n)))

/-- The actual set of L2 value/gradient pairs realized by globally C1,
mean-zero matrix fields. Its closure is a concrete approximation space;
identifying that closure with the full weak Sobolev graph is not asserted. -/
def smoothMeanZeroPairs {rank : ℕ} (x₀ : Domain) (r : ℝ) :
    Set (WeakSobolevClosed.Ambient (rank := rank) (ball x₀ r)) :=
  {z | ∃ f : Domain → MatrixFiber rank, ContDiff ℝ 1 f ∧
    z.fst =ᵐ[domainMeasure (ball x₀ r)] f ∧
    z.snd =ᵐ[domainMeasure (ball x₀ r)] coordinateGradient f ∧
    (∫ x, z.fst x ∂domainMeasure (ball x₀ r)) = 0}

/-- Poincare is proved on the entire actual closure of smooth mean-zero
pairs, with no supplied domain inequality or sequence of approximants. -/
theorem norm_le_on_smooth_graphClosure {rank : ℕ} (x₀ : Domain) {r : ℝ}
    (hr : 0 < r) (z : WeakSobolevClosed.Ambient (rank := rank) (ball x₀ r))
    (hz : z ∈ closure (smoothMeanZeroPairs x₀ r)) :
    ‖z.fst‖ ≤ 8 * r * ‖z.snd‖ := by
  apply closure_minimal (s := smoothMeanZeroPairs x₀ r)
    (t := {w | ‖w.fst‖ ≤ 8 * r * ‖w.snd‖}) ?_ ?_ hz
  · rintro w ⟨f, hf, hq, hD, hm⟩
    exact smooth_meanZero_norm_le x₀ hr hf w.fst w.snd hq hD hm
  · exact isClosed_le
      (WeakSobolevClosed.valueProjection (ball x₀ r)).continuous.norm
      (continuous_const.mul (WeakSobolevClosed.gradientProjection (ball x₀ r)).continuous.norm)

end Coordinates

end
end YangMillsUniqueness.Spatial.BallPoincare
