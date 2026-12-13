import YangMillsUniqueness.Analysis.SmallTime

/-!
# The weighted overlap integral

Derive (4.51) from (4.50) with actual Lebesgue integrals. Integrability of
`Λ * H` is proved by domination. Integrability of `t * Λ` also supplies a
positive interval on which every prefix has sufficiently small mass.
-/

open Set MeasureTheory

namespace YangMillsUniqueness.Comparison

/-- The weighted integral estimate (4.51), including product integrability. -/
theorem weighted_overlap_integral_le
    {P Λ H : ℝ → ℝ} {T t C : ℝ}
    (ht : t ∈ Icc 0 T) (hC : 0 ≤ C)
    (hP : ∀ u ∈ Icc 0 T, 0 ≤ P u)
    (hΛ : ∀ u ∈ Icc 0 T, 0 ≤ Λ u)
    (hH : ∀ u ∈ Icc 0 T, 0 ≤ H u)
    (hPi : IntegrableOn P (Icc 0 T))
    (hweighted : IntegrableOn (fun u => u * Λ u) (Icc 0 T))
    (hΛm : AEStronglyMeasurable Λ (volume.restrict (Icc 0 T)))
    (hHm : AEStronglyMeasurable H (volume.restrict (Icc 0 T)))
    (hbound : ∀ u ∈ Icc 0 T, H u ≤ C * u * ∫ v in Icc 0 u, P v) :
    IntegrableOn (fun u => Λ u * H u) (Icc 0 t) ∧
    (∫ u in Icc 0 t, Λ u * H u) ≤
      C * (∫ v in Icc 0 t, P v) * (∫ u in Icc 0 t, u * Λ u) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hprefix (u : ℝ) (hu : u ∈ Icc 0 t) :
      (∫ v in Icc 0 u, P v) ≤ ∫ v in Icc 0 t, P v := by
    apply setIntegral_mono_set (hPi.mono_set hsub)
    · exact (ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall (fun v hv => hP v (hsub hv)))
    · exact Filter.Eventually.of_forall (fun v hv => ⟨hv.1, hv.2.trans hu.2⟩)
  have hpoint (u : ℝ) (hu : u ∈ Icc 0 t) :
      Λ u * H u ≤ (C * ∫ v in Icc 0 t, P v) * (u * Λ u) := by
    calc
      Λ u * H u ≤ Λ u * (C * u * ∫ v in Icc 0 u, P v) :=
        mul_le_mul_of_nonneg_left (hbound u (hsub hu)) (hΛ u (hsub hu))
      _ ≤ Λ u * (C * u * ∫ v in Icc 0 t, P v) := by
        apply mul_le_mul_of_nonneg_left _ (hΛ u (hsub hu))
        exact mul_le_mul_of_nonneg_left (hprefix u hu) (mul_nonneg hC hu.1)
      _ = _ := by ring
  have hmajor : IntegrableOn
      (fun u => (C * ∫ v in Icc 0 t, P v) * (u * Λ u)) (Icc 0 t) :=
    (hweighted.mono_set hsub).const_mul _
  have hmeasure := Measure.restrict_mono_set volume hsub
  have hi : IntegrableOn (fun u => Λ u * H u) (Icc 0 t) := by
    apply hmajor.mono' ((hΛm.mono_measure hmeasure).mul (hHm.mono_measure hmeasure))
    apply (ae_restrict_iff' measurableSet_Icc).2
    exact Filter.Eventually.of_forall (fun u hu => by
      rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hΛ u (hsub hu)) (hH u (hsub hu)))]
      exact hpoint u hu)
  refine ⟨hi, ?_⟩
  have hm := setIntegral_mono_on hi hmajor measurableSet_Icc hpoint
  simpa only [integral_const_mul] using hm

/-- Integrability supplies a positive interval on which all weighted prefixes
meet the smallness threshold used in (4.58). -/
theorem exists_uniform_small_weighted_mass {Λ : ℝ → ℝ} {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C)
    (hΛ : ∀ u ∈ Icc 0 T, 0 ≤ Λ u)
    (hint : IntegrableOn (fun u => u * Λ u) (Icc 0 T)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
      ∀ t ∈ Icc 0 τ, C * (∫ u in Icc 0 t, u * Λ u) ≤ 1 / 2 := by
  obtain ⟨τ, hτpos, hτT, hsmall⟩ := exists_small_integral_mass hT hint (2 * C)
  refine ⟨τ, hτpos, hτT, ?_⟩
  intro t ht
  have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT
  have hmono : (∫ u in Icc 0 t, u * Λ u) ≤ ∫ u in Icc 0 τ, u * Λ u := by
    apply setIntegral_mono_set (hint.mono_set hsub)
    · exact (ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall (fun u hu => mul_nonneg hu.1 (hΛ u (hsub hu))))
    · exact Filter.Eventually.of_forall (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩)
  have h := mul_le_mul_of_nonneg_left hmono hC
  nlinarith

end YangMillsUniqueness.Comparison
