import YangMillsUniqueness.Analysis.WeakTimeDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import YangMillsUniqueness.Model.WeakSolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From the actual Bochner primitive to the distributional time derivative

The integration-by-parts identity is derived by Fubini on a triangle.
No pointwise differentiability of the L2 velocity is assumed.
The same primitive satisfies the full finite-disjoint-interval epsilon--delta
definition of absolute continuity and is continuous up to both endpoints.
-/

namespace YangMillsUniqueness.PrimitiveWeakDerivative
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff

/-- Reversing integration over the time triangle, for actual integrable
scalar fields. This is the rough-primitive integration-by-parts ingredient. -/
theorem integral_primitive_mul {a b : ℝ} {g h : ℝ → ℝ}
    (hg : IntegrableOn g (Icc a b)) (hh : IntegrableOn h (Icc a b)) :
    (∫ t in Icc a b, (∫ s in a..t, g s) * h t) =
      ∫ s in Icc a b, g s * (∫ t in s..b, h t) := by
  let k : ℝ → ℝ → ℝ := fun s t => if s ≤ t then g s * h t else 0
  have hk : Integrable (Function.uncurry k)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    exact (hg.mul_prod hh).indicator (measurableSet_le measurable_fst measurable_snd)
  have hleft (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in Icc a b, k s t) = (∫ s in a..t, g s) * h t := by
    have hset : Iic t ∩ Icc a b = Icc a t := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor <;> intro hs <;> constructor <;> grind
    calc
      (∫ s in Icc a b, k s t) =
          ∫ s in Icc a b, (Iic t).indicator (fun s => g s * h t) s := by rfl
      _ = ∫ s in Icc a t, g s * h t := by
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict
          measurableSet_Iic, hset]
      _ = (∫ s in a..t, g s) * h t := by
        rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le ht.1]
  have hright (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ t in Icc a b, k s t) = g s * (∫ t in s..b, h t) := by
    have hset : Ici s ∩ Icc a b = Icc s b := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor <;> intro ht <;> constructor <;> grind
    calc
      (∫ t in Icc a b, k s t) =
          ∫ t in Icc a b, (Ici s).indicator (fun t => g s * h t) t := by rfl
      _ = ∫ t in Icc s b, g s * h t := by
        rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict
          measurableSet_Ici, hset]
      _ = g s * (∫ t in s..b, h t) := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le hs.2]
  calc
    _ = ∫ t in Icc a b, ∫ s in Icc a b, k s t :=
      setIntegral_congr_fun measurableSet_Icc (fun t ht => (hleft t ht).symm)
    _ = ∫ s in Icc a b, ∫ t in Icc a b, k s t := (integral_integral_swap hk).symm
    _ = _ := setIntegral_congr_fun measurableSet_Icc hright

/-- Integration by parts for an integrable scalar velocity and its actual
primitive. Only C1 regularity and zero endpoint values of the test are used. -/
theorem integral_affine_primitive_mul_deriv {a b c : ℝ} (hab : a ≤ b)
    {g η : ℝ → ℝ} (hg : IntegrableOn g (Icc a b))
    (hη : ContDiff ℝ 1 η) (hηa : η a = 0) (hηb : η b = 0) :
    (∫ t in Icc a b, (c + ∫ s in a..t, g s) * deriv η t) =
      -(∫ t in Icc a b, g t * η t) := by
  have hd := hη.continuous_deriv_one
  have hgu : IntegrableOn g (uIcc a b) := by
    rwa [uIcc_of_le hab]
  have hprim : ContinuousOn (fun t => ∫ s in a..t, g s) (Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := a) (b := b) hgu
    rwa [uIcc_of_le hab] at hc
  have hparts := integral_primitive_mul hg (hd.integrableOn_Icc)
  have hzero : (∫ t in Icc a b, deriv η t) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_deriv_eq_sub (fun _ _ => hη.differentiable_one _)
        (hd.intervalIntegrable a b), hηa, hηb, sub_self]
  have hderiv (s : ℝ) : (∫ t in s..b, deriv η t) = -η s := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun _ _ => hη.differentiable_one _)
      (hd.intervalIntegrable s b), hηb, zero_sub]
  calc
    _ = (∫ t in Icc a b, c * deriv η t) +
        ∫ t in Icc a b, (∫ s in a..t, g s) * deriv η t := by
      simp_rw [add_mul]
      exact integral_add ((continuous_const.mul hd).integrableOn_Icc)
        ((hprim.mul hd.continuousOn).integrableOn_compact isCompact_Icc)
    _ = -(∫ t in Icc a b, g t * η t) := by
      rw [integral_const_mul, hzero, mul_zero, zero_add, hparts]
      simp only [hderiv, mul_neg, integral_neg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The literal scalar-test weak derivative in `Model` follows from a
Bochner primitive of a genuine global L2 velocity. -/
theorem hasWeakTimeDerivative_of_primitive {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → H} {A₀ : H} (v : Lp H 2 volume)
    (hprimitive : ∀ t ∈ Icc 0 T, A t - A₀ = ∫ s in 0..t, v s) :
    Model.HasWeakTimeDerivative A v T := by
  intro w η hη
  have hv : IntegrableOn v (Icc 0 T) :=
    integrableOn_Lp_of_measure_ne_top v (by norm_num) measure_Icc_lt_top.ne
  have hg : IntegrableOn (fun t => inner ℝ (v t) w) (Icc 0 T) := hv.inner_const w
  have hη₁ : ContDiff ℝ 1 η := hη.1.of_le (by simp)
  have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hη.2.2 h).1.false)
  have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hη.2.2 h).2.false)
  have hpair (t : ℝ) (ht : t ∈ Icc 0 T) :
      inner ℝ (A t) w = inner ℝ A₀ w + ∫ s in 0..t, inner ℝ (v s) w := by
    have hlocal : IntervalIntegrable v volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      exact hv.mono_set (Icc_subset_Icc le_rfl ht.2)
    have hi : (∫ s in 0..t, inner ℝ (v s) w) = inner ℝ (∫ s in 0..t, v s) w := by
      calc
        _ = ∫ s in 0..t, inner ℝ w (v s) := by
          apply intervalIntegral.integral_congr
          intro s _
          exact real_inner_comm _ _
        _ = inner ℝ w (∫ s in 0..t, v s) :=
          (innerSL ℝ w).intervalIntegral_comp_comm hlocal
        _ = _ := real_inner_comm _ _
    rw [hi, ← inner_add_left]
    congr 1
    exact (eq_add_of_sub_eq (hprimitive t ht)).trans (add_comm _ _)
  calc
    _ = ∫ t in Icc 0 T,
        (inner ℝ A₀ w + ∫ s in 0..t, inner ℝ (v s) w) * deriv η t :=
      setIntegral_congr_fun measurableSet_Icc (fun t ht => congrArg (· * deriv η t) (hpair t ht))
    _ = _ := integral_affine_primitive_mul_deriv hT hg hη₁ hη0 hηT

/-- The standard epsilon--delta definition of absolute continuity on a
closed interval. Half-open cells allow adjacent intervals to share an
endpoint. The pinned Mathlib has no function-level absolute-continuity
predicate, so the full finite-disjoint-interval condition is written here. -/
def AbsolutelyContinuousOnInterval (A : ℝ → H) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (s t : Fin n → ℝ),
    (∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b) →
    Pairwise (fun i j => Disjoint (Ioc (s i) (t i)) (Ioc (s j) (t j))) →
    (∑ i, (t i - s i)) < δ → (∑ i, ‖A (t i) - A (s i)‖) < ε

/-- The actual integral of the norm is small on sets of small measure. -/
theorem exists_small_set_integral_norm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E}
    (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ U : Set X, μ U ≤ ENNReal.ofReal δ →
      (∫ x in U, ‖f x‖ ∂μ) < ε := by
  have hfin : (∫⁻ x, ‖f x‖ₑ ∂μ) ≠ (⊤ : ℝ≥0∞) :=
    (hasFiniteIntegral_iff_enorm.mpr hf.2).ne
  obtain ⟨d, hd, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨δ, _hδ, hδpos, hδd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  refine ⟨δ, ENNReal.ofReal_pos.mp hδpos, fun U hU => ?_⟩
  have hi := hsmall U (hU.trans_lt hδd)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn] at hi
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hi

omit [CompleteSpace H] in
/-- An actual Bochner primitive of the constructed L2 velocity satisfies
the full finite-disjoint-interval definition of absolute continuity. -/
theorem absolutelyContinuousOnInterval_of_primitive {a b : ℝ}
    {A : ℝ → H} {A₀ : H} (v : Lp H 2 volume)
    (hprimitive : ∀ t ∈ Icc a b, A t - A₀ = ∫ s in a..t, v s) :
    AbsolutelyContinuousOnInterval A a b := by
  have hv : IntegrableOn v (Icc a b) :=
    integrableOn_Lp_of_measure_ne_top v (by norm_num) measure_Icc_lt_top.ne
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

omit [CompleteSpace H] in
/-- Continuity at both time endpoints is inherited from the actual
primitive, not postulated as an independent property of the limit. -/
theorem continuousOn_of_primitive {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → H} {A₀ : H} (v : Lp H 2 volume)
    (hprimitive : ∀ t ∈ Icc a b, A t - A₀ = ∫ s in a..t, v s) :
    ContinuousOn A (Icc a b) := by
  have hv : IntegrableOn v (Icc a b) :=
    integrableOn_Lp_of_measure_ne_top v (by norm_num) measure_Icc_lt_top.ne
  have hvu : IntegrableOn v (uIcc a b) := by rwa [uIcc_of_le hab]
  have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := a) (b := b) hvu
  rw [uIcc_of_le hab] at hp
  apply (continuousOn_const.add hp).congr
  intro t ht
  exact (eq_add_of_sub_eq (hprimitive t ht)).trans (add_comm _ _)

/-- The constructed limiting primitive has all of the literal temporal
regularity fields needed by `Model`: continuous trace, L2 velocity, and
the scalar-test weak derivative. Absolute continuity is also proved. -/
theorem temporal_regularity_of_primitive {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → H} {A₀ : H} (v : Lp H 2 volume)
    (hprimitive : ∀ t ∈ Icc 0 T, A t - A₀ = ∫ s in 0..t, v s) :
    ContinuousOn A (Icc 0 T) ∧
      MemLp (fun t => v t) 2 (volume.restrict (Icc 0 T)) ∧
      Model.HasWeakTimeDerivative A v T ∧ AbsolutelyContinuousOnInterval A 0 T :=
  ⟨continuousOn_of_primitive hT v hprimitive,
    (Lp.memLp v).mono_measure Measure.restrict_le_self,
    hasWeakTimeDerivative_of_primitive hT v hprimitive,
    absolutelyContinuousOnInterval_of_primitive v hprimitive⟩

end
end YangMillsUniqueness.PrimitiveWeakDerivative
