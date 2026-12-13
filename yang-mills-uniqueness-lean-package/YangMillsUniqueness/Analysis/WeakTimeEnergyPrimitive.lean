import YangMillsUniqueness.Analysis.PrimitiveWeakDerivative

/-!
# The Hilbert energy identity for an actual Bochner primitive

The chain rule is proved directly by Fubini on the time triangle.  In
particular, no differentiability or energy identity for the path is an
input.  The velocity need only be Bochner integrable on the interval.
-/

namespace YangMillsUniqueness.WeakTimeEnergyPrimitive
noncomputable section
open MeasureTheory Set
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem integral_inner_left {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → H} (hf : Integrable f μ) (w : H) :
    (∫ x, inner ℝ (f x) w ∂μ) = inner ℝ (∫ x, f x ∂μ) w := by
  calc
    _ = ∫ x, inner ℝ w (f x) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    _ = inner ℝ w (∫ x, f x ∂μ) := integral_inner hf _
    _ = _ := real_inner_comm _ _

omit [CompleteSpace H] in
private theorem integrable_inner_prod {a b : ℝ} {g h : ℝ → H}
    (hg : IntegrableOn g (Icc a b)) (hh : IntegrableOn h (Icc a b)) :
    Integrable (fun z : ℝ × ℝ => inner ℝ (g z.1) (h z.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  apply hg.op_fst_snd (continuous_fst.inner continuous_snd) _ hh
  exact ⟨1, fun x y => by simpa only [one_mul] using norm_inner_le_norm x y⟩

/-- Fubini over the time triangle for a real Hilbert inner product. -/
theorem integral_primitive_inner {a b : ℝ} {g h : ℝ → H}
    (hg : IntegrableOn g (Icc a b)) (hh : IntegrableOn h (Icc a b)) :
    (∫ t in Icc a b, inner ℝ (∫ s in a..t, g s) (h t)) =
      ∫ s in Icc a b, inner ℝ (g s) (∫ t in s..b, h t) := by
  let k : ℝ → ℝ → ℝ := fun s t => if s ≤ t then inner ℝ (g s) (h t) else 0
  have hk : Integrable (Function.uncurry k)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) :=
    (integrable_inner_prod hg hh).indicator
      (measurableSet_le measurable_fst measurable_snd)
  have hleft (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in Icc a b, k s t) = inner ℝ (∫ s in a..t, g s) (h t) := by
    have hset : Iic t ∩ Icc a b = Icc a t := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor <;> intro hs <;> constructor <;> grind
    calc
      _ = ∫ s in Icc a b, (Iic t).indicator (fun s => inner ℝ (g s) (h t)) s := rfl
      _ = ∫ s in Icc a t, inner ℝ (g s) (h t) := by
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict
          measurableSet_Iic, hset]
      _ = inner ℝ (∫ s in Icc a t, g s) (h t) :=
        integral_inner_left (hg.mono_set (Icc_subset_Icc le_rfl ht.2)) _
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
  have hright (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ t in Icc a b, k s t) = inner ℝ (g s) (∫ t in s..b, h t) := by
    have hset : Ici s ∩ Icc a b = Icc s b := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor <;> intro ht <;> constructor <;> grind
    calc
      _ = ∫ t in Icc a b, (Ici s).indicator (fun t => inner ℝ (g s) (h t)) t := rfl
      _ = ∫ t in Icc s b, inner ℝ (g s) (h t) := by
        rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict
          measurableSet_Ici, hset]
      _ = inner ℝ (g s) (∫ t in Icc s b, h t) :=
        integral_inner (hh.mono_set (Icc_subset_Icc hs.1 le_rfl)) _
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hs.2]
  calc
    _ = ∫ t in Icc a b, ∫ s in Icc a b, k s t :=
      setIntegral_congr_fun measurableSet_Icc (fun t ht => (hleft t ht).symm)
    _ = ∫ s in Icc a b, ∫ t in Icc a b, k s t := (integral_integral_swap hk).symm
    _ = _ := setIntegral_congr_fun measurableSet_Icc hright

/-- The quadratic term of a Bochner primitive is exactly the integral of
its pairing with its own velocity. -/
theorem norm_integral_sq {a b : ℝ} (hab : a ≤ b) {v : ℝ → H}
    (hv : IntegrableOn v (Icc a b)) :
    ‖∫ t in a..b, v t‖ ^ 2 =
      2 * ∫ t in Icc a b, inner ℝ (∫ s in a..t, v s) (v t) := by
  have hvab : IntervalIntegrable v volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hv
  have hvu : IntegrableOn v (uIcc a b) := by rwa [uIcc_of_le hab]
  have hp : ContinuousOn (fun t => ∫ s in a..t, v s) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := a) (b := b) hvu
    rwa [uIcc_of_le hab] at h
  have hI : IntegrableOn (fun t => inner ℝ (∫ s in a..t, v s) (v t)) (Icc a b) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
    apply (hv.norm.const_mul C).mono'
      (hp.aestronglyMeasurable measurableSet_Icc |>.inner hv.aestronglyMeasurable)
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun t ht =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _)))
  have hright (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in t..b, v s) = (∫ s in a..b, v s) - ∫ s in a..t, v s := by
    have hvat : IntervalIntegrable v volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hv.mono_set (Icc_subset_Icc le_rfl ht.2))
    exact (intervalIntegral.integral_interval_sub_left hvab hvat).symm
  have he := integral_primitive_inner hv hv
  have hI' : IntegrableOn (fun t => inner ℝ (v t) (∫ s in a..t, v s)) (Icc a b) := by
    simpa only [real_inner_comm] using hI
  have he' :
      (∫ t in Icc a b, inner ℝ (∫ s in a..t, v s) (v t)) =
      ‖∫ t in a..b, v t‖ ^ 2 -
        ∫ t in Icc a b, inner ℝ (∫ s in a..t, v s) (v t) := by
    calc
      _ = ∫ t in Icc a b, inner ℝ (v t)
          ((∫ s in a..b, v s) - ∫ s in a..t, v s) :=
        he.trans (setIntegral_congr_fun measurableSet_Icc
          (fun t ht => congrArg (inner ℝ (v t)) (hright t ht)))
      _ = (∫ t in Icc a b, inner ℝ (v t) (∫ s in a..b, v s)) -
          ∫ t in Icc a b, inner ℝ (v t) (∫ s in a..t, v s) := by
        simp_rw [inner_sub_right]
        exact integral_sub (hv.inner_const _) hI'
      _ = _ := by
        rw [integral_inner_left hv, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hab, real_inner_self_eq_norm_sq]
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => real_inner_comm _ _
  linarith

omit [CompleteSpace H] in
/-- The actual energy pairing is integrable: continuity supplies a
uniform bound for the path, while its velocity is integrable. -/
theorem integrable_pairing {a b : ℝ} {A v : ℝ → H}
    (hA : ContinuousOn A (Icc a b)) (hv : IntegrableOn v (Icc a b)) :
    IntegrableOn (fun t => inner ℝ (A t) (v t)) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  apply (hv.norm.const_mul C).mono'
    ((hA.aestronglyMeasurable measurableSet_Icc).inner hv.aestronglyMeasurable)
  exact (ae_restrict_iff' measurableSet_Icc).mpr
    (Filter.Eventually.of_forall fun t ht =>
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _)))

/-- The Hilbert norm-squared chain rule for the same path and velocity
in a literal Bochner primitive identity, including both endpoints. -/
theorem norm_sq_sub_eq_integral_of_primitive {a b : ℝ} (hab : a ≤ b)
    {A v : ℝ → H} (hv : IntegrableOn v (Icc a b))
    (hprimitive : ∀ t ∈ Icc a b, A t - A a = ∫ s in a..t, v s) :
    ‖A b‖ ^ 2 - ‖A a‖ ^ 2 =
      2 * ∫ t in Icc a b, inner ℝ (A t) (v t) := by
  have hvu : IntegrableOn v (uIcc a b) := by rwa [uIcc_of_le hab]
  have hp : ContinuousOn (fun t => ∫ s in a..t, v s) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := a) (b := b) hvu
    rwa [uIcc_of_le hab] at h
  have hpI := integrable_pairing hp hv
  have hA (t : ℝ) (ht : t ∈ Icc a b) :
      A t = A a + ∫ s in a..t, v s := by
    exact (eq_add_of_sub_eq (hprimitive t ht)).trans (add_comm _ _)
  have hsplit : (∫ t in Icc a b, inner ℝ (A t) (v t)) =
      inner ℝ (A a) (∫ t in a..b, v t) +
        ∫ t in Icc a b, inner ℝ (∫ s in a..t, v s) (v t) := by
    calc
      _ = ∫ t in Icc a b, inner ℝ (A a) (v t) +
          inner ℝ (∫ s in a..t, v s) (v t) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        dsimp only
        rw [hA t ht, inner_add_left]
      _ = (∫ t in Icc a b, inner ℝ (A a) (v t)) +
          ∫ t in Icc a b, inner ℝ (∫ s in a..t, v s) (v t) :=
        integral_add (hv.const_inner _) hpI
      _ = _ := by
        rw [integral_inner hv, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hab]
  rw [hA b ⟨hab, le_rfl⟩, norm_add_sq_real, hsplit]
  have hq := norm_integral_sq hab hv
  linarith

end
end YangMillsUniqueness.WeakTimeEnergyPrimitive
