import YangMillsUniqueness.Analysis.OverlapLpEstimate

/-!
# Overlap estimates for physical spacetime representatives

The coercion of an `Lp` class is selected by the quotient construction; it
need not preserve time continuity of a physical representative. Here all
pointwise ODE and continuity assumptions concern separately supplied raw
spacetime fields. Their identification with the Bochner `Lp` curves is
only almost everywhere in space at each time. Joint measurability is
required of the raw fields, not of the quotient-selected representatives.

The duality/Fubini argument is carried out directly on the raw fields.
In particular, no uncountable intersection of spatial null sets is used.
-/

open Set MeasureTheory
open scoped ENNReal Topology

namespace YangMillsUniqueness.OverlapRepresentatives

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The cubic duality bound is invariant under replacement by an actual
spatial representative. -/
theorem integral_cubic_mul_raw_norm_le
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (H : Lp V 4 μ) (F : Lp W 4 μ) (f : X → W)
    (hf : F =ᵐ[μ] f) :
    Integrable (fun x => ‖H x‖ ^ 3 * ‖f x‖) μ ∧
    (∫ x, ‖H x‖ ^ 3 * ‖f x‖ ∂μ) ≤ ‖H‖ ^ 3 * ‖F‖ := by
  have heq : (fun x => ‖H x‖ ^ 3 * ‖F x‖) =ᵐ[μ]
      fun x => ‖H x‖ ^ 3 * ‖f x‖ := by
    filter_upwards [hf] with x hx
    rw [hx]
  obtain ⟨hi, hb⟩ := OverlapLpEstimate.integral_cubic_mul_norm_le H F
  exact ⟨hi.congr heq, (integral_congr_ae heq).symm.trans_le hb⟩

/-- Integral Minkowski with all spacetime measurability assumptions on raw
representatives. Per-time almost-everywhere identifications suffice. -/
theorem norm_le_integral_norm_add_of_raw_pointwise_bound
    {T V W : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite μ] [SFinite ν]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    (H : Lp V 4 μ) (S₁ S₂ : T → Lp W 4 μ) (s₁ s₂ : T → X → W)
    (hS₁ : Integrable S₁ ν) (hS₂ : Integrable S₂ ν)
    (hr₁ : ∀ t, S₁ t =ᵐ[μ] s₁ t) (hr₂ : ∀ t, S₂ t =ᵐ[μ] s₂ t)
    (hm₁ : AEStronglyMeasurable (fun p : T × X => s₁ p.1 p.2) (ν.prod μ))
    (hm₂ : AEStronglyMeasurable (fun p : T × X => s₂ p.1 p.2) (ν.prod μ))
    (hpoint : ∀ᵐ x ∂μ, ‖H x‖ ≤ ∫ t, (‖s₁ t x‖ + ‖s₂ t x‖) ∂ν) :
    ‖H‖ ≤ ∫ t, (‖S₁ t‖ + ‖S₂ t‖) ∂ν := by
  let K : T × X → ℝ := fun p => ‖H p.2‖ ^ 3 * (‖s₁ p.1 p.2‖ + ‖s₂ p.1 p.2‖)
  have hKnonneg (p : T × X) : 0 ≤ K p := by dsimp only [K]; positivity
  have hKm : AEStronglyMeasurable K (ν.prod μ) :=
    ((Lp.memLp H).aestronglyMeasurable.comp_snd.norm.pow 3).mul (hm₁.norm.add hm₂.norm)
  have hKi (t : T) : Integrable (fun x => K (t, x)) μ := by
    have hi := (integral_cubic_mul_raw_norm_le H (S₁ t) (s₁ t) (hr₁ t)).1.add
      (integral_cubic_mul_raw_norm_le H (S₂ t) (s₂ t) (hr₂ t)).1
    change Integrable (fun x => ‖H x‖ ^ 3 * (‖s₁ t x‖ + ‖s₂ t x‖)) μ
    convert hi using 1
    funext x
    exact mul_add _ _ _
  have hKb (t : T) : (∫ x, K (t, x) ∂μ) ≤ ‖H‖ ^ 3 * (‖S₁ t‖ + ‖S₂ t‖) := by
    simp only [K, mul_add]
    rw [integral_add (integral_cubic_mul_raw_norm_le H (S₁ t) (s₁ t) (hr₁ t)).1
      (integral_cubic_mul_raw_norm_le H (S₂ t) (s₂ t) (hr₂ t)).1]
    exact add_le_add (integral_cubic_mul_raw_norm_le H (S₁ t) (s₁ t) (hr₁ t)).2
      (integral_cubic_mul_raw_norm_le H (S₂ t) (s₂ t) (hr₂ t)).2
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
      _ ≤ ‖H x‖ ^ 3 * (∫ t, (‖s₁ t x‖ + ‖s₂ t x‖) ∂ν) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = ∫ t, K (t, x) ∂ν := (integral_const_mul _ _).symm
  have hswap : (∫ x, ∫ t, K (t, x) ∂ν ∂μ) = ∫ t, ∫ x, K (t, x) ∂μ ∂ν :=
    (integral_integral_swap hKprod).symm
  have hmajor : (∫ t, ∫ x, K (t, x) ∂μ ∂ν) ≤
      ‖H‖ ^ 3 * ∫ t, (‖S₁ t‖ + ‖S₂ t‖) ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono_ae hKprod.integral_prod_left
      ((hS₁.norm.add hS₂.norm).const_mul (‖H‖ ^ 3)) (Filter.Eventually.of_forall hKb)
  rw [hswap, OverlapLpEstimate.integral_norm_pow_four_eq H] at hQ
  have hfinal := hQ.trans hmajor
  by_cases hz : ‖H‖ = 0
  · rw [hz]
    exact integral_nonneg fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hpos : 0 < ‖H‖ := (norm_nonneg H).lt_of_ne' hz
    apply (mul_le_mul_iff_right₀ (pow_pos hpos 3)).mp
    simpa only [show (4 : ℕ) = 3 + 1 from rfl, pow_succ] using hfinal

/-- The raw spacetime field is integrable when its `Lp` classes are
Bochner integrable and the spatial domain has finite volume. This Fubini
statement gives pointwise-in-space time integrability for the ODE. -/
theorem spacetime_integrable_of_integrable_L4_representative
    {T V : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    [NormedAddCommGroup V] [IsFiniteMeasure μ]
    (S : T → Lp V 4 μ) (s : T → X → V) (hS : Integrable S ν)
    (hr : ∀ t, S t =ᵐ[μ] s t)
    (hm : AEStronglyMeasurable (fun p : T × X => s p.1 p.2) (ν.prod μ)) :
    Integrable (fun p : T × X => s p.1 p.2) (ν.prod μ) := by
  apply (integrable_prod_iff hm).mpr
  refine ⟨Filter.Eventually.of_forall (fun t =>
    ((Lp.memLp (S t)).integrable (by norm_num)).congr (hr t)), ?_⟩
  apply (hS.norm.mul_const ((μ.real univ) ^ (3 / (4 : ℝ)))).mono' hm.norm.integral_prod_right'
  filter_upwards with t
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (s t x))]
  have heq : (fun x => ‖S t x‖) =ᵐ[μ] fun x => ‖s t x‖ := by
    filter_upwards [hr t] with x hx
    rw [hx]
  rw [← integral_congr_ae heq]
  exact OverlapLpEstimate.integral_norm_le_volume_factor_mul_lp_norm (S t)

/-- The L4-space/L2-time estimate transfers from physical representatives
without imposing time regularity on the coercions of `Lp` classes. -/
theorem norm_sq_le_time_integral_of_raw_pointwise_bound
    {V W : Type*} [SFinite μ] [NormedAddCommGroup V] [NormedAddCommGroup W]
    (H : Lp V 4 μ) (S₁ S₂ : ℝ → Lp W 4 μ) (s₁ s₂ : ℝ → X → W) {a b : ℝ}
    (hab : a ≤ b)
    (hS₁ : MemLp S₁ 2 (volume.restrict (Icc a b)))
    (hS₂ : MemLp S₂ 2 (volume.restrict (Icc a b)))
    (hr₁ : ∀ t, S₁ t =ᵐ[μ] s₁ t) (hr₂ : ∀ t, S₂ t =ᵐ[μ] s₂ t)
    (hm₁ : AEStronglyMeasurable (fun p : ℝ × X => s₁ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hm₂ : AEStronglyMeasurable (fun p : ℝ × X => s₂ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hpoint : ∀ᵐ x ∂μ, ‖H x‖ ≤ ∫ t in Icc a b, (‖s₁ t x‖ + ‖s₂ t x‖)) :
    ‖H‖ ^ 2 ≤ 2 * (b - a) * ∫ t in Icc a b, (‖S₁ t‖ ^ 2 + ‖S₂ t‖ ^ 2) := by
  have hb := norm_le_integral_norm_add_of_raw_pointwise_bound H S₁ S₂ s₁ s₂
    (hS₁.integrable (by norm_num)) (hS₂.integrable (by norm_num)) hr₁ hr₂ hm₁ hm₂ hpoint
  have hI : 0 ≤ ∫ t in Icc a b, (‖S₁ t‖ + ‖S₂ t‖) :=
    integral_nonneg fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg H) hI).mpr hb).trans
    (OverlapLpEstimate.integral_norm_add_sq_le_length hab hS₁ hS₂)

/-- The actual matrix overlap ODE implies the L4 bound for the endpoint
class. Every pointwise trace, continuity, and derivative hypothesis is on
the physical field `h` or the raw temporal fields `s₁,s₂`. The endpoint
and temporal `Lp` identifications are only spatial almost-everywhere
equalities. This theorem still requires the displayed classical-in-time
pointwise ODE regularity; it does not construct weak-flow traces. -/
theorem matrix_overlap_l4_sq_bound_of_representatives
    [IsFiniteMeasure μ] {rank : ℕ}
    (H : Lp (Geometry.MatrixFiber rank) 4 μ)
    (h Q si sj s₁ s₂ : ℝ → X → Geometry.MatrixFiber rank)
    (S₁ S₂ : ℝ → Lp (Geometry.MatrixFiber rank) 4 μ) {a b : ℝ}
    (hab : a ≤ b)
    (hS₁ : MemLp S₁ 2 (volume.restrict (Icc a b)))
    (hS₂ : MemLp S₂ 2 (volume.restrict (Icc a b)))
    (hrH : H =ᵐ[μ] h b)
    (hr₁ : ∀ t, S₁ t =ᵐ[μ] s₁ t) (hr₂ : ∀ t, S₂ t =ᵐ[μ] s₂ t)
    (hm₁ : AEStronglyMeasurable (fun p : ℝ × X => s₁ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hm₂ : AEStronglyMeasurable (fun p : ℝ × X => s₂ p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (hh : ∀ᵐ x ∂μ, ContinuousOn (fun t => h t x) (Icc a b))
    (hQ : ∀ᵐ x ∂μ, ContinuousOn (fun t => Q t x) (Icc a b))
    (hs₁c : ∀ᵐ x ∂μ, ContinuousOn (fun t => s₁ t x) (Ioo a b))
    (hs₂c : ∀ᵐ x ∂μ, ContinuousOn (fun t => s₂ t x) (Ioo a b))
    (hQl : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      Geometry.MatrixFiber.transpose (Q t x) * Q t x = 1)
    (hQr : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b,
      Q t x * Geometry.MatrixFiber.transpose (Q t x) = 1)
    (hsi : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      Geometry.MatrixFiber.transpose (si t x) = -(si t x))
    (hsj : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      Geometry.MatrixFiber.transpose (sj t x) = -(sj t x))
    (hderiv : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b, HasDerivAt (fun u => h u x)
      (h t x * sj t x - si t x * h t x + (Q t x * s₂ t x - s₁ t x * Q t x)) t)
    (hzero : ∀ᵐ x ∂μ, h a x = 0) :
    ‖H‖ ^ 2 ≤ 2 * (b - a) * ∫ t in Icc a b, (‖S₁ t‖ ^ 2 + ‖S₂ t‖ ^ 2) := by
  have hsp₁ := spacetime_integrable_of_integrable_L4_representative S₁ s₁
    (hS₁.integrable (by norm_num)) hr₁ hm₁
  have hsp₂ := spacetime_integrable_of_integrable_L4_representative S₂ s₂
    (hS₂.integrable (by norm_num)) hr₂ hm₂
  apply norm_sq_le_time_integral_of_raw_pointwise_bound H S₁ S₂ s₁ s₂ hab
    hS₁ hS₂ hr₁ hr₂ hm₁ hm₂
  filter_upwards [hsp₁.prod_left_ae, hsp₂.prod_left_ae, hrH, hh, hQ, hs₁c, hs₂c,
    hQl, hQr, hsi, hsj, hderiv, hzero]
    with x hs₁i hs₂i hrHx hhx hQx hs₁cx hs₂cx hQlx hQrx hsix hsjx hdx hzx
  rw [hrHx]
  have hb := Gauge.overlap_norm_le_integral_temporal_difference hhx hQx hs₁cx hs₂cx
    hs₁i hs₂i hQlx hQrx hsix hsjx hdx hzx b ⟨hab, le_rfl⟩
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using hb

end

end YangMillsUniqueness.OverlapRepresentatives
