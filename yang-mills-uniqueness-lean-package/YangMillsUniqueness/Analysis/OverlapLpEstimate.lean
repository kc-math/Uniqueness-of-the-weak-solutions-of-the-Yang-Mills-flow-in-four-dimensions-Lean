import YangMillsUniqueness.Analysis.ForcedSkewEstimate
import YangMillsUniqueness.Gauge.ForcedMatrixEstimate
import YangMillsUniqueness.Reuse.LpCommutator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Spatial L4 and time L2 overlap bounds

The spatial norm estimate is derived by a duality proof of integral
Minkowski: multiply the pointwise overlap bound by its own cubed norm,
apply Fubini, and use actual Lp Holder products. No spatial norm bound
is supplied as a hypothesis. Joint measurability of the chosen spacetime
representatives is explicit. Spatial Poincare--Sobolev remains separate.
-/

open Set MeasureTheory
open scoped ENNReal Topology

namespace YangMillsUniqueness

noncomputable section

namespace OverlapLpEstimate

local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Exact relation between the actual L4 norm and its quartic integral. -/
theorem integral_norm_pow_four_eq {V : Type*} [NormedAddCommGroup V]
    (H : Lp V 4 μ) : (∫ x, ‖H x‖ ^ 4 ∂μ) = ‖H‖ ^ 4 := by
  have hn : ‖H‖ = (∫ x, ‖H x‖ ^ 4 ∂μ) ^ (1 / (4 : ℝ)) := by
    rw [Lp.norm_def, (Lp.memLp H).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    norm_num [ENNReal.toReal_ofReal, Real.rpow_nonneg (integral_nonneg fun x =>
      Real.rpow_nonneg (norm_nonneg (H x)) _) _]
    positivity
  have hi : 0 ≤ ∫ x, ‖H x‖ ^ 4 ∂μ := integral_nonneg fun x => pow_nonneg (norm_nonneg _) _
  rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hi]
  norm_num

/-- The cubic duality pairing is integrable and bounded in genuine L4 norms.
It is proved using two actual L4-by-L4-to-L2 products. -/
theorem integral_cubic_mul_norm_le
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (H : Lp V 4 μ) (F : Lp W 4 μ) :
    Integrable (fun x => ‖H x‖ ^ 3 * ‖F x‖) μ ∧
    (∫ x, ‖H x‖ ^ 3 * ‖F x‖ ∂μ) ≤ ‖H‖ ^ 3 * ‖F‖ := by
  let h : Lp ℝ 4 μ := (Lp.memLp H).norm.toLp (fun x => ‖H x‖)
  let f : Lp ℝ 4 μ := (Lp.memLp F).norm.toLp (fun x => ‖F x‖)
  let h2 : Lp ℝ 2 μ := (ContinuousLinearMap.mul ℝ ℝ).holder 2 h h
  let hf : Lp ℝ 2 μ := (ContinuousLinearMap.mul ℝ ℝ).holder 2 h f
  have h2ae : h2 =ᵐ[μ] fun x => h x * h x :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder h h
  have hfae : hf =ᵐ[μ] fun x => h x * f x :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder h f
  have heq : (fun x => inner ℝ (h2 x) (hf x)) =ᵐ[μ]
      fun x => ‖H x‖ ^ 3 * ‖F x‖ := by
    filter_upwards [h2ae, hfae, (Lp.memLp H).norm.coeFn_toLp,
      (Lp.memLp F).norm.coeFn_toLp] with x hx hy hH hF
    change h x = ‖H x‖ at hH
    change f x = ‖F x‖ at hF
    rw [hx, hy, hH, hF]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hh : ‖h‖ = ‖H‖ := by
    dsimp only [h]
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp H).aestronglyMeasurable, Lp.norm_def]
  have hhf : ‖f‖ = ‖F‖ := by
    dsimp only [f]
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp F).aestronglyMeasurable, Lp.norm_def]
  have hprod (u w : Lp ℝ 4 μ) :
      ‖(ContinuousLinearMap.mul ℝ ℝ).holder 2 u w‖ ≤ ‖u‖ * ‖w‖ := by
    apply ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le
      (r := (2 : ℝ≥0∞)) u w).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) (norm_nonneg u))
      (norm_nonneg w)
  have hh2 : ‖h2‖ ≤ ‖H‖ * ‖H‖ := by simpa only [h2, hh] using hprod h h
  have hhf2 : ‖hf‖ ≤ ‖H‖ * ‖F‖ := by simpa only [hf, hh, hhf] using hprod h f
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) h2 hf).congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← L2.inner_def]
  have hb := (real_inner_le_norm h2 hf).trans
    (mul_le_mul hh2 hhf2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  convert hb using 1
  ring

/-- Integral Minkowski in the form needed for overlap discrepancies.
Joint measurability is required of the actual chosen representatives. -/
theorem norm_le_integral_norm_add_of_pointwise_bound
    {T V W : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite μ] [SFinite ν]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    (H : Lp V 4 μ) (S₁ S₂ : T → Lp W 4 μ)
    (hS₁ : Integrable S₁ ν) (hS₂ : Integrable S₂ ν)
    (hm₁ : AEStronglyMeasurable (fun p : T × X => S₁ p.1 p.2) (ν.prod μ))
    (hm₂ : AEStronglyMeasurable (fun p : T × X => S₂ p.1 p.2) (ν.prod μ))
    (hpoint : ∀ᵐ x ∂μ, ‖H x‖ ≤ ∫ t, (‖S₁ t x‖ + ‖S₂ t x‖) ∂ν) :
    ‖H‖ ≤ ∫ t, (‖S₁ t‖ + ‖S₂ t‖) ∂ν := by
  let K : T × X → ℝ := fun p => ‖H p.2‖ ^ 3 * (‖S₁ p.1 p.2‖ + ‖S₂ p.1 p.2‖)
  have hKnonneg (p : T × X) : 0 ≤ K p := by dsimp only [K]; positivity
  have hKm : AEStronglyMeasurable K (ν.prod μ) :=
    ((Lp.memLp H).aestronglyMeasurable.comp_snd.norm.pow 3).mul (hm₁.norm.add hm₂.norm)
  have hKi (t : T) : Integrable (fun x => K (t, x)) μ := by
    have hi := (integral_cubic_mul_norm_le H (S₁ t)).1.add
      (integral_cubic_mul_norm_le H (S₂ t)).1
    change Integrable (fun x => ‖H x‖ ^ 3 * (‖S₁ t x‖ + ‖S₂ t x‖)) μ
    convert hi using 1
    funext x
    exact mul_add _ _ _
  have hKb (t : T) : (∫ x, K (t, x) ∂μ) ≤ ‖H‖ ^ 3 * (‖S₁ t‖ + ‖S₂ t‖) := by
    simp only [K, mul_add]
    rw [integral_add (integral_cubic_mul_norm_le H (S₁ t)).1
      (integral_cubic_mul_norm_le H (S₂ t)).1]
    exact add_le_add (integral_cubic_mul_norm_le H (S₁ t)).2
      (integral_cubic_mul_norm_le H (S₂ t)).2
  have hKprod : Integrable K (ν.prod μ) := by
    apply (integrable_prod_iff hKm).mpr
    refine ⟨Filter.Eventually.of_forall hKi, ?_⟩
    apply ((hS₁.norm.add hS₂.norm).const_mul (‖H‖ ^ 3)).mono'
      hKm.norm.integral_prod_right'
    filter_upwards with t
    have hn : (∫ x, ‖K (t, x)‖ ∂μ) = ∫ x, K (t, x) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => Real.norm_of_nonneg (hKnonneg (t, x))
    rw [hn, Real.norm_of_nonneg (integral_nonneg fun x => hKnonneg (t, x))]
    exact hKb t
  have hQ : (∫ x, ‖H x‖ ^ 4 ∂μ) ≤ ∫ x, ∫ t, K (t, x) ∂ν ∂μ := by
    apply integral_mono_ae ((Lp.memLp H).integrable_norm_pow (by decide : 4 ≠ 0))
      hKprod.integral_prod_right
    filter_upwards [hpoint] with x hx
    calc
      ‖H x‖ ^ 4 = ‖H x‖ ^ 3 * ‖H x‖ := by ring
      _ ≤ ‖H x‖ ^ 3 * (∫ t, (‖S₁ t x‖ + ‖S₂ t x‖) ∂ν) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = ∫ t, K (t, x) ∂ν := (integral_const_mul _ _).symm
  have hswap : (∫ x, ∫ t, K (t, x) ∂ν ∂μ) = ∫ t, ∫ x, K (t, x) ∂μ ∂ν :=
    (integral_integral_swap hKprod).symm
  have hmajor : (∫ t, ∫ x, K (t, x) ∂μ ∂ν) ≤
      ‖H‖ ^ 3 * ∫ t, (‖S₁ t‖ + ‖S₂ t‖) ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono_ae hKprod.integral_prod_left
      ((hS₁.norm.add hS₂.norm).const_mul (‖H‖ ^ 3)) (Filter.Eventually.of_forall hKb)
  rw [hswap, integral_norm_pow_four_eq H] at hQ
  have hfinal := hQ.trans hmajor
  by_cases hz : ‖H‖ = 0
  · rw [hz]
    exact integral_nonneg fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hpos : 0 < ‖H‖ := (norm_nonneg H).lt_of_ne' hz
    apply (mul_le_mul_iff_right₀ (pow_pos hpos 3)).mp
    simpa only [show (4 : ℕ) = 3 + 1 from rfl, pow_succ] using hfinal

/-- Cauchy--Schwarz for the sum of two actual time-dependent norms. -/
theorem integral_norm_add_sq_le_length
    {W : Type*} [NormedAddCommGroup W] {S₁ S₂ : ℝ → W} {a b : ℝ}
    (hab : a ≤ b) (hS₁ : MemLp S₁ 2 (volume.restrict (Icc a b)))
    (hS₂ : MemLp S₂ 2 (volume.restrict (Icc a b))) :
    (∫ u in Icc a b, (‖S₁ u‖ + ‖S₂ u‖)) ^ 2 ≤
      2 * (b - a) * ∫ u in Icc a b, (‖S₁ u‖ ^ 2 + ‖S₂ u‖ ^ 2) := by
  have hg : MemLp (fun u => ‖S₁ u‖ + ‖S₂ u‖) 2 (volume.restrict (Icc a b)) :=
    hS₁.norm.add hS₂.norm
  have hcs : (∫ u in a..b, (‖S₁ u‖ + ‖S₂ u‖)) ^ 2 ≤
      (b - a) * ∫ u in a..b, (‖S₁ u‖ + ‖S₂ u‖) ^ 2 := by
    have h := integral_norm_sq_le_length_mul_integral_sq hab hg
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h
  have hgi : IntervalIntegrable (fun u => (‖S₁ u‖ + ‖S₂ u‖) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    change Integrable _ (volume.restrict (Icc a b))
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow (by decide : 2 ≠ 0)
  have hsi2 : IntervalIntegrable (fun u => ‖S₁ u‖ ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hS₁.integrable_norm_pow (by decide : 2 ≠ 0)
  have hsj2 : IntervalIntegrable (fun u => ‖S₂ u‖ ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hS₂.integrable_norm_pow (by decide : 2 ≠ 0)
  have hJ : (∫ u in a..b, (‖S₁ u‖ + ‖S₂ u‖) ^ 2) ≤
      2 * ∫ u in a..b, (‖S₁ u‖ ^ 2 + ‖S₂ u‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hgi ((hsi2.add hsj2).const_mul 2)
    intro u _
    nlinarith [sq_nonneg (‖S₁ u‖ - ‖S₂ u‖)]
  have hmul := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hab)
  have hf : (∫ u in a..b, (‖S₁ u‖ + ‖S₂ u‖)) ^ 2 ≤
      2 * (b - a) * ∫ u in a..b, (‖S₁ u‖ ^ 2 + ‖S₂ u‖ ^ 2) := by nlinarith
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using hf

/-- The complete L4-in-space/L2-in-time estimate before Poincare--Sobolev.
This is the analytic Minkowski and Cauchy--Schwarz part of (4.49). -/
theorem norm_sq_le_time_integral_of_pointwise_bound
    {V W : Type*} [SFinite μ] [NormedAddCommGroup V] [NormedAddCommGroup W]
    (H : Lp V 4 μ) (S₁ S₂ : ℝ → Lp W 4 μ) {a b : ℝ}
    (hab : a ≤ b)
    (hS₁ : MemLp S₁ 2 (volume.restrict (Icc a b)))
    (hS₂ : MemLp S₂ 2 (volume.restrict (Icc a b)))
    (hm₁ : AEStronglyMeasurable (fun p : ℝ × X => S₁ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hm₂ : AEStronglyMeasurable (fun p : ℝ × X => S₂ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hpoint : ∀ᵐ x ∂μ, ‖H x‖ ≤ ∫ t in Icc a b, (‖S₁ t x‖ + ‖S₂ t x‖)) :
    ‖H‖ ^ 2 ≤ 2 * (b - a) * ∫ t in Icc a b, (‖S₁ t‖ ^ 2 + ‖S₂ t‖ ^ 2) := by
  have hb := norm_le_integral_norm_add_of_pointwise_bound H S₁ S₂
    (hS₁.integrable (by norm_num)) (hS₂.integrable (by norm_num)) hm₁ hm₂ hpoint
  have hI : 0 ≤ ∫ t in Icc a b, (‖S₁ t‖ + ‖S₂ t‖) :=
    integral_nonneg fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg H) hI).mpr hb).trans
    (integral_norm_add_sq_le_length hab hS₁ hS₂)

/-- The spatial Poincare--Sobolev estimate remains an explicit input here;
its numerical substitution into the derived L4/time estimate is checked. -/
theorem norm_sq_le_time_integral_of_poincare_bound
    {V W : Type*} [SFinite μ] [NormedAddCommGroup V] [NormedAddCommGroup W]
    (H : Lp V 4 μ) (S₁ S₂ : ℝ → Lp W 4 μ) {a b C : ℝ}
    (hab : a ≤ b)
    (hS₁ : MemLp S₁ 2 (volume.restrict (Icc a b)))
    (hS₂ : MemLp S₂ 2 (volume.restrict (Icc a b)))
    (hm₁ : AEStronglyMeasurable (fun p : ℝ × X => S₁ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hm₂ : AEStronglyMeasurable (fun p : ℝ × X => S₂ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hpoint : ∀ᵐ x ∂μ, ‖H x‖ ≤ ∫ t in Icc a b, (‖S₁ t x‖ + ‖S₂ t x‖))
    {P₁ P₂ : ℝ → ℝ} (hP₁ : IntegrableOn P₁ (Icc a b))
    (hP₂ : IntegrableOn P₂ (Icc a b))
    (hPS : ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖S₁ t‖ ^ 2 ≤ C * P₁ t ∧ ‖S₂ t‖ ^ 2 ≤ C * P₂ t) :
    ‖H‖ ^ 2 ≤ 2 * C * (b - a) * ∫ t in Icc a b, (P₁ t + P₂ t) := by
  have hbase := norm_sq_le_time_integral_of_pointwise_bound H S₁ S₂ hab hS₁ hS₂ hm₁ hm₂ hpoint
  have hcomp : (∫ t in Icc a b, (‖S₁ t‖ ^ 2 + ‖S₂ t‖ ^ 2)) ≤
      C * ∫ t in Icc a b, (P₁ t + P₂ t) := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      ((hS₁.integrable_norm_pow (by decide : 2 ≠ 0)).add
        (hS₂.integrable_norm_pow (by decide : 2 ≠ 0))) ((hP₁.add hP₂).const_mul C)
    filter_upwards [hPS] with t ht
    change ‖S₁ t‖ ^ 2 + ‖S₂ t‖ ^ 2 ≤ C * (P₁ t + P₂ t)
    nlinarith [ht.1, ht.2]
  have hm := mul_le_mul_of_nonneg_left hcomp
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hab))
  nlinarith

/-- Summation over a finite family gives (4.50) with an explicit coarse
constant. The common spatial measure permits zero extensions from charts;
no bound on the number of nonempty overlaps is needed for this version. -/
theorem sum_overlap_norm_sq_le_time_integral
    {I V W : Type*} [Fintype I] [SFinite μ]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    (H : I → I → Lp V 4 μ) (S : I → ℝ → Lp W 4 μ) {a b : ℝ}
    (hab : a ≤ b)
    (hS : ∀ i, MemLp (S i) 2 (volume.restrict (Icc a b)))
    (hm : ∀ i, AEStronglyMeasurable (fun p : ℝ × X => S i p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hpoint : ∀ i j, ∀ᵐ x ∂μ,
      ‖H i j x‖ ≤ ∫ t in Icc a b, (‖S i t x‖ + ‖S j t x‖)) :
    (∑ i, ∑ j, ‖H i j‖ ^ 2) ≤
      4 * Fintype.card I * (b - a) * ∫ t in Icc a b, ∑ i, ‖S i t‖ ^ 2 := by
  have hi (i : I) : IntegrableOn (fun t => ‖S i t‖ ^ 2) (Icc a b) :=
    (hS i).integrable_norm_pow (by decide : 2 ≠ 0)
  have hb (i j : I) : ‖H i j‖ ^ 2 ≤
      2 * (b - a) * ((∫ t in Icc a b, ‖S i t‖ ^ 2) +
        ∫ t in Icc a b, ‖S j t‖ ^ 2) := by
    have h := norm_sq_le_time_integral_of_pointwise_bound
      (H i j) (S i) (S j) hab (hS i) (hS j) (hm i) (hm j) (hpoint i j)
    rwa [integral_add (hi i) (hi j)] at h
  have hsum : (∑ i, ∑ j, 2 * (b - a) *
      ((∫ t in Icc a b, ‖S i t‖ ^ 2) + ∫ t in Icc a b, ‖S j t‖ ^ 2)) =
      4 * Fintype.card I * (b - a) * (∑ i, ∫ t in Icc a b, ‖S i t‖ ^ 2) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  calc
    (∑ i, ∑ j, ‖H i j‖ ^ 2) ≤ ∑ i, ∑ j, 2 * (b - a) *
        ((∫ t in Icc a b, ‖S i t‖ ^ 2) + ∫ t in Icc a b, ‖S j t‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = 4 * Fintype.card I * (b - a) * (∑ i, ∫ t in Icc a b, ‖S i t‖ ^ 2) := hsum
    _ = 4 * Fintype.card I * (b - a) * ∫ t in Icc a b, ∑ i, ‖S i t‖ ^ 2 := by
      rw [integral_finsetSum _ (fun i _ => hi i)]

/-- On a finite-volume chart, the spatial L1 norm is bounded by the
spatial L4 norm with the explicit volume factor. -/
theorem integral_norm_le_volume_factor_mul_lp_norm
    {V : Type*} [NormedAddCommGroup V] [IsFiniteMeasure μ] (F : Lp V 4 μ) :
    (∫ x, ‖F x‖ ∂μ) ≤ ‖F‖ * (μ.real univ) ^ (3 / (4 : ℝ)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (f := fun x => F x) (p := 1) (q := 4) (by norm_num) (Lp.memLp F).aestronglyMeasurable
  norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one] at h
  have hfinite : eLpNorm (fun x => F x) 4 μ * μ univ ^ (3 / (4 : ℝ)) ≠ ∞ := by
    apply ENNReal.mul_ne_top (Lp.memLp F).eLpNorm_ne_top
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have ht := ENNReal.toReal_mono hfinite h
  rw [eLpNorm_one_eq_lintegral_enorm (Lp.memLp F).aestronglyMeasurable, ← integral_norm_eq_lintegral_enorm
    (Lp.memLp F).aestronglyMeasurable, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at ht
  exact ht

/-- Bochner L1-in-time L4 control and joint representative measurability
imply actual spacetime integrability on a finite-volume chart. -/
theorem spacetime_integrable_of_integrable_L4
    {T V : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    [NormedAddCommGroup V] [IsFiniteMeasure μ]
    (S : T → Lp V 4 μ) (hS : Integrable S ν)
    (hm : AEStronglyMeasurable (fun p : T × X => S p.1 p.2) (ν.prod μ)) :
    Integrable (fun p : T × X => S p.1 p.2) (ν.prod μ) := by
  apply (integrable_prod_iff hm).mpr
  refine ⟨Filter.Eventually.of_forall (fun t => (Lp.memLp (S t)).integrable (by norm_num)), ?_⟩
  apply (hS.norm.mul_const ((μ.real univ) ^ (3 / (4 : ℝ)))).mono' hm.norm.integral_prod_right'
  filter_upwards with t
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (S t x))]
  exact integral_norm_le_volume_factor_mul_lp_norm (S t)

/-- Concrete matrix version combining the forced skew ODE, spatial L4
Minkowski, and time Cauchy--Schwarz. Pointwise time integrability is derived
from Bochner L2-in-time L4 data and finite chart volume. Only the genuine
pointwise representatives, their continuity/traces, and ODE remain inputs. -/
theorem matrix_overlap_l4_sq_bound
    [IsFiniteMeasure μ] {rank : ℕ}
    (H : ℝ → Lp (Geometry.MatrixFiber rank) 4 μ)
    (Q si sj : ℝ → X → Geometry.MatrixFiber rank)
    (S₁ S₂ : ℝ → Lp (Geometry.MatrixFiber rank) 4 μ) {a b : ℝ}
    (hab : a ≤ b)
    (hS₁ : MemLp S₁ 2 (volume.restrict (Icc a b)))
    (hS₂ : MemLp S₂ 2 (volume.restrict (Icc a b)))
    (hm₁ : AEStronglyMeasurable (fun p : ℝ × X => S₁ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hm₂ : AEStronglyMeasurable (fun p : ℝ × X => S₂ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hH : ∀ᵐ x ∂μ, ContinuousOn (fun t => H t x) (Icc a b))
    (hQ : ∀ᵐ x ∂μ, ContinuousOn (fun t => Q t x) (Icc a b))
    (hS₁c : ∀ᵐ x ∂μ, ContinuousOn (fun t => S₁ t x) (Ioo a b))
    (hS₂c : ∀ᵐ x ∂μ, ContinuousOn (fun t => S₂ t x) (Ioo a b))
    (hQl : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      Geometry.MatrixFiber.transpose (Q t x) * Q t x = 1)
    (hQr : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      Q t x * Geometry.MatrixFiber.transpose (Q t x) = 1)
    (hsi : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      Geometry.MatrixFiber.transpose (si t x) = -(si t x))
    (hsj : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      Geometry.MatrixFiber.transpose (sj t x) = -(sj t x))
    (hderiv : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b, HasDerivAt (fun u => H u x)
      (H t x * sj t x - si t x * H t x + (Q t x * S₂ t x - S₁ t x * Q t x)) t)
    (hzero : ∀ᵐ x ∂μ, H a x = 0) :
    ‖H b‖ ^ 2 ≤ 2 * (b - a) * ∫ t in Icc a b, (‖S₁ t‖ ^ 2 + ‖S₂ t‖ ^ 2) := by
  have hsp₁ := spacetime_integrable_of_integrable_L4 S₁
    (hS₁.integrable (by norm_num)) hm₁
  have hsp₂ := spacetime_integrable_of_integrable_L4 S₂
    (hS₂.integrable (by norm_num)) hm₂
  apply norm_sq_le_time_integral_of_pointwise_bound (H b) S₁ S₂ hab hS₁ hS₂ hm₁ hm₂
  filter_upwards [hsp₁.prod_left_ae, hsp₂.prod_left_ae, hH, hQ, hS₁c, hS₂c,
    hQl, hQr, hsi, hsj, hderiv, hzero]
    with x hS₁i hS₂i hHx hQx hS₁cx hS₂cx hQlx hQrx hsix hsjx hdx hzx
  have hb := Gauge.overlap_norm_le_integral_temporal_difference hHx hQx hS₁cx hS₂cx
    hS₁i hS₂i hQlx hQrx hsix hsjx hdx hzx b ⟨hab, le_rfl⟩
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using hb

end OverlapLpEstimate

end

end YangMillsUniqueness
