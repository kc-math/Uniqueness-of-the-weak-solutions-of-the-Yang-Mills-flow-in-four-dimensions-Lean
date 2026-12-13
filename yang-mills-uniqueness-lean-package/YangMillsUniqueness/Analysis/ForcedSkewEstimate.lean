import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# Forced orthogonal-velocity estimate

This proves the norm estimate behind (4.48) from the derivative equation,
using the regularized norm `sqrt (‖f‖² + ε²)` and then removing `ε`.
The forcing norm may be unbounded near the initial time: it is integrable
on the whole interval and continuous only in its interior. The solution
itself must have a continuous endpoint trace and an interior derivative.
No norm-energy identity or target comparison inequality is assumed.

Instantiating the orthogonal component with matrix skew multiplication and
establishing the hypotheses for the paper's weak gauge representatives are
separate tasks.
-/

open Set MeasureTheory
open scoped Topology

namespace YangMillsUniqueness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The derivative of the regularized norm uses only the forcing component
when the remaining velocity is orthogonal to the curve. -/
theorem hasDerivAt_regularized_norm_of_orthogonal
    {f : ℝ → V} {v F : V} {t ε : ℝ}
    (hε : 0 < ε) (hderiv : HasDerivAt f (v + F) t)
    (horth : inner ℝ (f t) v = 0) :
    HasDerivAt (fun u => Real.sqrt (‖f u‖ ^ 2 + ε ^ 2))
      ((2 * inner ℝ (f t) F) / (2 * Real.sqrt (‖f t‖ ^ 2 + ε ^ 2))) t := by
  have hpos : 0 < ‖f t‖ ^ 2 + ε ^ 2 := by positivity
  simpa only [inner_add_right, horth, zero_add] using
    (hderiv.norm_sq.add_const (ε ^ 2)).sqrt (ne_of_gt hpos)

/-- Cauchy--Schwarz gives the correct bound for the regularized derivative,
without dividing by `‖f‖` at its zeros. -/
theorem regularized_norm_derivative_le (x F : V) {ε : ℝ} (hε : 0 < ε) :
    (2 * inner ℝ x F) / (2 * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ≤ ‖F‖ := by
  have hpos : 0 < Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hnorm : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))).2
  have hi := (real_inner_le_norm x F).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg F))
  nlinarith

/-- The forced orthogonal-velocity norm estimate, valid through the initial
trace and with an integrable forcing coefficient singular at that trace. -/
theorem norm_le_initial_add_integral_of_orthogonal_velocity
    {f v F : ℝ → V} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (v t + F t) t)
    (horth : ∀ t ∈ Ioo a b, inner ℝ (f t) (v t) = 0)
    (hFcont : ContinuousOn (fun t => ‖F t‖) (Ioo a b))
    (hFint : IntervalIntegrable (fun t => ‖F t‖) volume a b) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ ‖f a‖ + ∫ u in a..t, ‖F u‖ := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hprim : ContinuousOn (fun t => ∫ u in a..t, ‖F u‖) (Icc a b) := by
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hFint (left_mem_uIcc : a ∈ uIcc a b)
  have hprimderiv : ∀ u ∈ Ioo a b,
      HasDerivAt (fun t => ∫ z in a..t, ‖F z‖) ‖F u‖ u := by
    intro u hu
    apply intervalIntegral.integral_hasDerivAt_right
    · apply hFint.mono_set
      rw [uIcc_of_le hu.1.le, uIcc_of_le hab]
      exact Icc_subset_Icc_right hu.2.le
    · exact hFcont.stronglyMeasurableAtFilter isOpen_Ioo u hu
    · exact hFcont.continuousAt (isOpen_Ioo.mem_nhds hu)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hcont : ContinuousOn
      (fun u => Real.sqrt (‖f u‖ ^ 2 + ε ^ 2) - ∫ z in a..u, ‖F z‖) (Icc a b) :=
    ((hf.norm.pow 2).add continuousOn_const).sqrt.sub hprim
  have hanti : AntitoneOn
      (fun u => Real.sqrt (‖f u‖ ^ 2 + ε ^ 2) - ∫ z in a..u, ‖F z‖) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
    · intro u hu
      have hui : u ∈ Ioo a b := by simpa only [interior_Icc] using hu
      exact ((hasDerivAt_regularized_norm_of_orthogonal hε
        (hderiv u hui) (horth u hui)).sub (hprimderiv u hui)).hasDerivWithinAt
    · intro u hu
      exact sub_nonpos.mpr (regularized_norm_derivative_le (f u) (F u) hε)
  have hbound := hanti ⟨le_rfl, hab⟩ ht ht.1
  simp only [intervalIntegral.integral_same, sub_zero] at hbound
  have hnorm : ‖f t‖ ≤ Real.sqrt (‖f t‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have hinitial : Real.sqrt (‖f a‖ ^ 2 + ε ^ 2) ≤ ‖f a‖ + ε := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ ‖f a‖ + ε)).2
    nlinarith [norm_nonneg (f a)]
  linarith

/-- Zero initial discrepancy gives the precise time integral estimate in
(4.48) after identifying the orthogonal and forcing components. -/
theorem norm_le_integral_of_zero_initial_orthogonal_velocity
    {f v F : ℝ → V} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (v t + F t) t)
    (horth : ∀ t ∈ Ioo a b, inner ℝ (f t) (v t) = 0)
    (hFcont : ContinuousOn (fun t => ‖F t‖) (Ioo a b))
    (hFint : IntervalIntegrable (fun t => ‖F t‖) volume a b)
    (hzero : f a = 0) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ ∫ u in a..t, ‖F u‖ := by
  simpa only [hzero, norm_zero, zero_add] using
    norm_le_initial_add_integral_of_orthogonal_velocity hf hderiv horth hFcont hFint

omit [InnerProductSpace ℝ V] in
/-- Cauchy--Schwarz in time, with the actual interval length. -/
theorem integral_norm_sq_le_length_mul_integral_sq
    {F : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hF : MemLp F 2 (volume.restrict (Icc a b))) :
    (∫ u in a..b, ‖F u‖) ^ 2 ≤ (b - a) * ∫ u in a..b, ‖F u‖ ^ 2 := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Icc a b)) Real.HolderConjugate.two_two
    (f := fun u => ‖F u‖) (g := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun u => norm_nonneg (F u))
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (by simpa using hF.norm) (by simpa using (memLp_const (1 : ℝ) :
      MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Icc a b))))
  have hbound : (∫ u in Icc a b, ‖F u‖) ≤
      Real.sqrt (∫ u in Icc a b, ‖F u‖ ^ 2) * Real.sqrt (b - a) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const,
      smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hab,
      ← Real.sqrt_eq_rpow] using h
  have hQ : 0 ≤ ∫ u in Icc a b, ‖F u‖ ^ 2 :=
    integral_nonneg fun u => sq_nonneg _
  have hI : 0 ≤ ∫ u in Icc a b, ‖F u‖ := integral_nonneg fun u => norm_nonneg _
  have hsq := (sq_le_sq₀ hI (by positivity :
      0 ≤ Real.sqrt (∫ u in Icc a b, ‖F u‖ ^ 2) * Real.sqrt (b - a))).mpr hbound
  rw [mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt (sub_nonneg.mpr hab)] at hsq
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc,
    mul_comm] using hsq

/-- With zero initial discrepancy and square-integrable forcing, the
squared norm has the `time × accumulated forcing energy` bound. -/
theorem norm_sq_le_length_mul_integral_sq_of_orthogonal_velocity
    {f v F : ℝ → V} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (v t + F t) t)
    (horth : ∀ t ∈ Ioo a b, inner ℝ (f t) (v t) = 0)
    (hFcont : ContinuousOn (fun t => ‖F t‖) (Ioo a b))
    (hF : MemLp F 2 (volume.restrict (Icc a b))) (hzero : f a = 0) :
    ∀ t ∈ Icc a b, ‖f t‖ ^ 2 ≤ (t - a) * ∫ u in a..t, ‖F u‖ ^ 2 := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hFint : IntervalIntegrable (fun u => ‖F u‖) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hF.norm.integrable (by norm_num)
  have hb := norm_le_integral_of_zero_initial_orthogonal_velocity
    hf hderiv horth hFcont hFint hzero t ht
  have hI : 0 ≤ ∫ u in a..t, ‖F u‖ :=
    intervalIntegral.integral_nonneg_of_ae ht.1
      (Filter.Eventually.of_forall fun u => norm_nonneg (F u))
  have hsq := (sq_le_sq₀ (norm_nonneg (f t)) hI).mpr hb
  exact hsq.trans (integral_norm_sq_le_length_mul_integral_sq ht.1
    (hF.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2))))

end YangMillsUniqueness
