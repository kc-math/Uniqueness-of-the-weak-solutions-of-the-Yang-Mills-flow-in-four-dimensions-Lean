import YangMillsUniqueness.Analysis.IntegralUniqueness
import YangMillsUniqueness.Analysis.Continuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gauge recovery from an integrable-velocity formulation

The statements below use the genuine Bochner-integral formulation
`f t = f a + ∫ u in Icc a t, v u`. No energy identity is an input.
A locally integrable bound `‖v t‖ ≤ h t * ‖f t‖` suffices for uniqueness,
including coefficients which are unbounded near the initial time.

This is an alternative to the skew-adjoint energy argument in (4.62)-(4.63).
It applies in particular to matrix-valued right-multiplication equations with
integrable coefficients. Identifying an abstract absolutely continuous curve
with its integrated weak derivative, and obtaining the pointwise-in-space
integral equation from the geometric gauge construction, remain separate
analytic tasks. The present pinned Mathlib does not supply the full AC FTC.
-/

open Set MeasureTheory

namespace YangMillsUniqueness

/-- Small mass can be chosen after any restart time, not only after zero. -/
theorem exists_small_integral_mass_after {h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hint : IntegrableOn h (Icc a b)) :
    ∃ c : ℝ, a < c ∧ c ≤ b ∧ (∫ t in Icc a c, h t) < 1 := by
  have hcont := (intervalIntegral.continuousOn_primitive_Icc hint) a
    (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hcont 1 (by norm_num)
  let c := min ((a + b) / 2) (a + δ / 2)
  have hac : a < c := lt_min (by linarith) (by linarith)
  have hcb : c ≤ b := (min_le_left _ _).trans (by linarith)
  have hcδ : c - a < δ := by
    have := min_le_right ((a + b) / 2) (a + δ / 2)
    dsimp only [c]
    linarith
  have hd : dist c a < δ := by simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hac)]
    using hcδ
  have hnear_c := hnear ⟨hac.le, hcb⟩ hd
  refine ⟨c, hac, hcb, ?_⟩
  have habs : |∫ t in Icc a c, h t| < 1 := by
    simpa [Real.dist_eq] using hnear_c
  exact (le_abs_self _).trans_lt habs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuity is derived from the integrable velocity, including at time zero. -/
theorem continuousOn_of_integral_velocity {f v : ℝ → V} {a b : ℝ}
    (hv : IntegrableOn v (Icc a b))
    (hrep : ∀ t ∈ Icc a b, f t = f a + ∫ u in Icc a t, v u) :
    ContinuousOn f (Icc a b) := by
  apply (continuousOn_const.add (intervalIntegral.continuousOn_primitive_Icc hv)).congr
  intro t ht
  exact hrep t ht

/-- The initial-time integral equation gives an integral equation after every
restart time. This is a consequence of additivity of the Bochner integral. -/
theorem integral_velocity_increment {f v : ℝ → V} {a b s t : ℝ}
    (hv : IntegrableOn v (Icc a b))
    (hrep : ∀ r ∈ Icc a b, f r = f a + ∫ u in Icc a r, v u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    f t - f s = ∫ u in Icc s t, v u := by
  have hvs : IntervalIntegrable v volume a s := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
    exact hv.mono_set (Icc_subset_Icc_right hs.2)
  have hvt : IntervalIntegrable v volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact hv.mono_set (Icc_subset_Icc_right ht.2)
  rw [hrep t ht, hrep s hs, add_sub_add_left_eq_sub,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_of_le hs.1, ← intervalIntegral.integral_of_le hst]
  exact intervalIntegral.integral_interval_sub_left hvt hvs

/-- Uniqueness for an integrated ODE with an `L1` growth coefficient.
The velocity inequality is only required almost everywhere. -/
theorem integral_curve_eq_zero_of_l1_bound {f v : ℝ → V} {h : ℝ → ℝ} {a b : ℝ}
    (hv : IntegrableOn v (Icc a b))
    (hhint : IntegrableOn h (Icc a b))
    (hh : ∀ t ∈ Icc a b, 0 ≤ h t)
    (hrep : ∀ t ∈ Icc a b, f t = f a + ∫ u in Icc a t, v u)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc a b), ‖v t‖ ≤ h t * ‖f t‖)
    (hzero : f a = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  have hf := continuousOn_of_integral_velocity hv hrep
  have hclosed : IsClosed ({t | f t = 0} ∩ Icc a b) := by
    convert isClosed_Icc.isClosed_eq hf (continuousOn_const (c := (0 : V))) using 1
    ext t
    simp only [mem_inter_iff,mem_ofPred_eq,mem_Icc,and_comm]
  apply eqOn_of_closed_coincidence_and_forward_restart hclosed hzero
  intro s hs hfs
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  obtain ⟨c, hsc, hcb, hmass⟩ :=
    exists_small_integral_mass_after hs.2 (hhint.mono_set hsub)
  have hsmallsub : Icc s c ⊆ Icc a b := Icc_subset_Icc hs.1 hcb
  have hhsmall := hhint.mono_set hsmallsub
  have hprod : IntegrableOn (fun t => h t * ‖f t‖) (Icc s c) :=
    hhsmall.mul_continuousOn (hf.mono hsmallsub).norm isCompact_Icc
  have hnormzero : ∀ t ∈ Icc s c, ‖f t‖ = 0 := by
    apply eq_zero_of_integral_contraction isCompact_Icc measurableSet_Icc
      (hf.mono hsmallsub).norm (fun _ _ => norm_nonneg _)
      (fun t ht => hh t (hsmallsub ht)) hhsmall hprod (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa using hmass)
    intro t ht
    have hst : Icc s t ⊆ Icc s c := Icc_subset_Icc_right ht.2
    have hstfull : Icc s t ⊆ Icc a b := hst.trans hsmallsub
    have hincr := integral_velocity_increment hv hrep ⟨hs.1, hs.2.le⟩
      (hsmallsub ht) ht.1
    have hboundst : ∀ᵐ u ∂volume.restrict (Icc s t),
        ‖v u‖ ≤ h u * ‖f u‖ := ae_restrict_of_ae_restrict_of_subset hstfull hbound
    have hnormbound : ‖f t‖ ≤ ∫ u in Icc s t, h u * ‖f u‖ := by
      rw [hfs, sub_zero] at hincr
      rw [hincr]
      exact norm_integral_le_of_norm_le (hprod.mono_set hst) hboundst
    have hmono : (∫ u in Icc s t, h u * ‖f u‖) ≤
        ∫ u in Icc s c, h u * ‖f u‖ := by
      apply setIntegral_mono_set hprod
      · exact (ae_restrict_iff' measurableSet_Icc).2
          (Filter.Eventually.of_forall (fun u hu => mul_nonneg
            (hh u (hsmallsub hu)) (norm_nonneg _)))
      · exact Filter.Eventually.of_forall (fun u hu => hst hu)
    simpa using hnormbound.trans hmono
  exact ⟨c, hsc, hcb, fun t ht => norm_eq_zero.mp (hnormzero t ht)⟩

/-- Two integrated curves with the same initial value and an integrable
Lipschitz bound for their velocities coincide on the whole interval. -/
theorem integral_curves_eq_of_l1_lipschitz {f g vf vg : ℝ → V} {h : ℝ → ℝ} {a b : ℝ}
    (hvf : IntegrableOn vf (Icc a b)) (hvg : IntegrableOn vg (Icc a b))
    (hhint : IntegrableOn h (Icc a b)) (hh : ∀ t ∈ Icc a b, 0 ≤ h t)
    (hrep_f : ∀ t ∈ Icc a b, f t = f a + ∫ u in Icc a t, vf u)
    (hrep_g : ∀ t ∈ Icc a b, g t = g a + ∫ u in Icc a t, vg u)
    (hbound : ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖vf t - vg t‖ ≤ h t * ‖f t - g t‖)
    (hinit : f a = g a) : ∀ t ∈ Icc a b, f t = g t := by
  have hrep : ∀ t ∈ Icc a b,
      f t - g t = (f a - g a) + ∫ u in Icc a t, (vf u - vg u) := by
    intro t ht
    rw [integral_sub (hvf.mono_set (Icc_subset_Icc_right ht.2))
      (hvg.mono_set (Icc_subset_Icc_right ht.2)), hrep_f t ht, hrep_g t ht]
    abel
  have hz := integral_curve_eq_zero_of_l1_bound (hvf.sub hvg) hhint hh hrep
    hbound (sub_eq_zero.mpr hinit)
  intro t ht
  exact sub_eq_zero.mp (hz t ht)

/-- Gauge recovery for a right-multiplication ODE, using only an integrable
coefficient and the integrated equations. No pointwise derivative at the
initial time, bounded coefficient, or assumed norm-energy identity is needed. -/
theorem eq_of_integrated_right_multiplication
    {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    {f g s : ℝ → R} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hs : IntegrableOn s (Icc a b))
    (hrep_f : ∀ t ∈ Icc a b, f t = f a + ∫ u in Icc a t, f u * s u)
    (hrep_g : ∀ t ∈ Icc a b, g t = g a + ∫ u in Icc a t, g u * s u)
    (hinit : f a = g a) : ∀ t ∈ Icc a b, f t = g t := by
  apply integral_curves_eq_of_l1_lipschitz
    (hs.continuousOn_mul hf isCompact_Icc)
    (hs.continuousOn_mul hg isCompact_Icc) hs.norm
    (fun _ _ => norm_nonneg _) hrep_f hrep_g _ hinit
  exact Filter.Eventually.of_forall fun t => by
    rw [← sub_mul, mul_comm ‖s t‖]
    exact norm_mul_le _ _

/-- An integrated two-sided linear equation has unique solutions for `L1`
left and right coefficients, without commutativity or skew-adjointness. -/
theorem eq_of_integrated_two_sided_multiplication
    {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    {f g l r : ℝ → R} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hl : IntegrableOn l (Icc a b)) (hr : IntegrableOn r (Icc a b))
    (hrep_f : ∀ t ∈ Icc a b,
      f t = f a + ∫ u in Icc a t, (l u * f u + f u * r u))
    (hrep_g : ∀ t ∈ Icc a b,
      g t = g a + ∫ u in Icc a t, (l u * g u + g u * r u))
    (hinit : f a = g a) : ∀ t ∈ Icc a b, f t = g t := by
  have hvf := (hl.mul_continuousOn hf isCompact_Icc).add
    (hr.continuousOn_mul hf isCompact_Icc)
  have hvg := (hl.mul_continuousOn hg isCompact_Icc).add
    (hr.continuousOn_mul hg isCompact_Icc)
  apply integral_curves_eq_of_l1_lipschitz hvf hvg (hl.norm.add hr.norm)
    (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hrep_f hrep_g _ hinit
  exact Filter.Eventually.of_forall fun t => by
    have heq : l t * f t + f t * r t - (l t * g t + g t * r t) =
        l t * (f t - g t) + (f t - g t) * r t := by
      simp only [mul_sub, sub_mul]
      abel
    change ‖l t * f t + f t * r t - (l t * g t + g t * r t)‖ ≤
      (‖l t‖ + ‖r t‖) * ‖f t - g t‖
    rw [heq]
    calc
      _ ≤ ‖l t * (f t - g t)‖ + ‖(f t - g t) * r t‖ := norm_add_le _ _
      _ ≤ ‖l t‖ * ‖f t - g t‖ + ‖f t - g t‖ * ‖r t‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (‖l t‖ + ‖r t‖) * ‖f t - g t‖ := by ring

/-- Fubini supplies the time-integrability required for gauge recovery at
almost every spatial point. The common full-measure set supports equality
for every time in the interval, not merely a separate null set for each time. -/
theorem ae_eq_of_spacetime_integrated_right_multiplication
    {X R : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    [NormedRing R] [NormedSpace ℝ R]
    {f g s : X → ℝ → R} {a b : ℝ}
    (hs : Integrable (fun p : X × ℝ => s p.1 p.2)
      (μ.prod (volume.restrict (Icc a b))))
    (hf : ∀ᵐ x ∂μ, ContinuousOn (f x) (Icc a b))
    (hg : ∀ᵐ x ∂μ, ContinuousOn (g x) (Icc a b))
    (hrep_f : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      f x t = f x a + ∫ u in Icc a t, f x u * s x u)
    (hrep_g : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      g x t = g x a + ∫ u in Icc a t, g x u * s x u)
    (hinit : ∀ᵐ x ∂μ, f x a = g x a) :
    ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, f x t = g x t := by
  filter_upwards [hs.prod_right_ae, hf, hg, hrep_f, hrep_g, hinit]
    with x hsx hfx hgx hrep_fx hrep_gx hinitx
  exact eq_of_integrated_right_multiplication hfx hgx hsx hrep_fx hrep_gx hinitx

/-- The square-integrable spacetime temporal components used in the paper
meet the coefficient-integrability requirement on a finite-volume chart. -/
theorem ae_eq_of_l2_spacetime_integrated_right_multiplication
    {X R : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedRing R] [NormedSpace ℝ R]
    {f g s : X → ℝ → R} {a b : ℝ}
    (hs : MemLp (fun p : X × ℝ => s p.1 p.2) 2
      (μ.prod (volume.restrict (Icc a b))))
    (hf : ∀ᵐ x ∂μ, ContinuousOn (f x) (Icc a b))
    (hg : ∀ᵐ x ∂μ, ContinuousOn (g x) (Icc a b))
    (hrep_f : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      f x t = f x a + ∫ u in Icc a t, f x u * s x u)
    (hrep_g : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      g x t = g x a + ∫ u in Icc a t, g x u * s x u)
    (hinit : ∀ᵐ x ∂μ, f x a = g x a) :
    ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, f x t = g x t := by
  exact ae_eq_of_spacetime_integrated_right_multiplication
    (hs.integrable (by norm_num)) hf hg hrep_f hrep_g hinit

end YangMillsUniqueness
