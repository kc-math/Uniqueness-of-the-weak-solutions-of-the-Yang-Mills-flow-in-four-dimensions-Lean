import YangMillsUniqueness.Analysis.PrimitiveWeakDerivative

/-! The actual finite-disjoint-interval absolute continuity of a scalar
L1 primitive. This reuses the small-set-integral argument of the frozen
PrimitiveWeakDerivative source with its precise L1 hypothesis, rather
than requiring an L2 energy derivative. -/
namespace YangMillsUniqueness.IntegrableScalarPrimitive
noncomputable section
open MeasureTheory Set Filter PrimitiveWeakDerivative
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

theorem absolutelyContinuous {a b : ℝ} {A v : ℝ → ℝ} {A₀ : ℝ}
    (hv : IntegrableOn v (Icc a b))
    (hprimitive : ∀ t∈Icc a b,A t-A₀=∫ s in a..t,v s) :
    AbsolutelyContinuousOnInterval A a b := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_set_integral_norm hv hε
  refine ⟨δ, hδ, ?_⟩
  intro n s t hst hdisjoint hlength
  let U : Set ℝ := ⋃ i, Ioc (s i) (t i)
  have hUm : MeasurableSet U := MeasurableSet.iUnion (fun _ => measurableSet_Ioc)
  have hUs : U ⊆ Icc a b := by
    intro x hx
    obtain ⟨i, hix⟩ := mem_iUnion.mp hx
    exact ⟨(hst i).1.trans hix.1.le, hix.2.trans (hst i).2.2⟩
  have hmeasure : (volume.restrict (Icc a b)) U ≤ ENNReal.ofReal δ := by
    calc
      _ ≤ volume U := Measure.restrict_le_self U
      _ ≤ ∑ i, volume (Ioc (s i) (t i)) := measure_iUnion_fintype_le volume _
      _ = ENNReal.ofReal (∑ i, (t i - s i)) := by
        simp only [Real.volume_Ioc]
        exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hst i).2.1)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hlength.le
  have hsmallU : (∫ x in U, ‖v x‖) < ε := by
    have hh := hsmall U hmeasure
    rwa [Measure.restrict_restrict hUm, inter_eq_left.mpr hUs] at hh
  have hlocal (i : Fin n) : IntegrableOn v (Ioc (s i) (t i)) :=
    hv.mono_set (fun _ hx => ⟨(hst i).1.trans hx.1.le, hx.2.trans (hst i).2.2⟩)
  have hincrement (i : Fin n) : A (t i) - A (s i) = ∫ x in s i..t i, v x := by
    have hsi : s i ∈ Icc a b := ⟨(hst i).1, (hst i).2.1.trans (hst i).2.2⟩
    have hti : t i ∈ Icc a b := ⟨(hst i).1.trans (hst i).2.1, (hst i).2.2⟩
    have hsa : IntervalIntegrable v volume a (s i) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hsi.1).mpr
        (hv.mono_set (Icc_subset_Icc le_rfl hsi.2))
    have hta : IntervalIntegrable v volume a (t i) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hti.1).mpr
        (hv.mono_set (Icc_subset_Icc le_rfl hti.2))
    rw [← intervalIntegral.integral_interval_sub_left hta hsa,
      ← hprimitive (t i) hti, ← hprimitive (s i) hsi]
    abel
  calc
    (∑ i, ‖A (t i) - A (s i)‖) ≤ ∑ i, ∫ x in Ioc (s i) (t i), ‖v x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [hincrement i, intervalIntegral.integral_of_le (hst i).2.1]
      exact norm_integral_le_integral_norm _
    _ = ∫ x in U, ‖v x‖ :=
      (integral_iUnion_fintype (fun _ => measurableSet_Ioc) hdisjoint
        (fun i => (hlocal i).norm)).symm
    _ < ε := hsmallU

end
end YangMillsUniqueness.IntegrableScalarPrimitive
