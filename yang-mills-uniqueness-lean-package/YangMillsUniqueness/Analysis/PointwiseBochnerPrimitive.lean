import YangMillsUniqueness.Analysis.JointLpRepresentative
import YangMillsUniqueness.Analysis.RestrictedWeakTimePrimitive
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Pointwise spatial representatives of the actual Bochner primitive

An L2-time velocity with values in spatial L2 has a constructed jointly
strongly measurable representative.  Its pointwise time integral
represents the spatial-L2 Bochner integral at every time.  A single
spatial full-measure set has L2 time velocities and continuous primitive
paths, including both endpoints.
-/

namespace YangMillsUniqueness.PointwiseBochnerPrimitive
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopology V] {μ : Measure X}

omit [CompleteSpace V] [SecondCountableTopology V] in
private theorem integral_norm_sq (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (f x) (f x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ f f := rfl
    _ = _ := real_inner_self_eq_norm_sq _

/-- A genuine jointly strongly measurable raw velocity. -/
def velocity (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ)) (t : ℝ) (x : X) : V :=
  JointLpRepresentative.raw (Lp.stronglyMeasurable v) t x

omit [InnerProductSpace ℝ V] in
theorem velocity_joint (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ)) :
    StronglyMeasurable (Function.uncurry (velocity v)) :=
  JointLpRepresentative.stronglyMeasurable_raw (Lp.stronglyMeasurable v)

omit [InnerProductSpace ℝ V] [SecondCountableTopology V] in
theorem velocity_ae (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ)) (t : ℝ) :
    velocity v t =ᵐ[μ] v t :=
  JointLpRepresentative.raw_ae (Lp.stronglyMeasurable v) t

variable [IsFiniteMeasure μ]

/-- Tonelli identifies the actual space--time L2 integrability from the
iterated L2 norm. No joint measurability assumption on coercions is used. -/
theorem velocity_memLp (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ))
    (ν : Measure ℝ) [SFinite ν] (hv : MemLp (fun t => v t) 2 ν) :
    MemLp (Function.uncurry (velocity v)) 2 (ν.prod μ) := by
  have hm := (velocity_joint v).aestronglyMeasurable (μ := ν.prod μ)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  have heq (t : ℝ) : (fun x => ‖velocity v t x‖ ^ 2) =ᵐ[μ]
      fun x => ‖v t x‖ ^ 2 := by
    filter_upwards [velocity_ae v t] with x hx
    rw [hx]
  have hs (t : ℝ) : Integrable (fun x => ‖velocity v t x‖ ^ 2) μ :=
    ((Lp.memLp (v t)).integrable_norm_pow (by decide : 2 ≠ 0)).congr (heq t).symm
  have hn (t : ℝ) : (∫ x, ‖velocity v t x‖ ^ 2 ∂μ) = ‖v t‖ ^ 2 := by
    rw [integral_congr_ae (heq t)]
    exact integral_norm_sq _
  refine ⟨Eventually.of_forall hs, ?_⟩
  have he : (fun t => ∫ x, ‖‖velocity v t x‖ ^ 2‖ ∂μ) = fun t => ‖v t‖ ^ 2 := by
    funext t
    simp only [norm_pow, norm_norm]
    exact hn t
  change Integrable (fun t => ∫ x, ‖‖velocity v t x‖ ^ 2‖ ∂μ) ν
  rw [he]
  exact hv.integrable_norm_pow (by decide : 2 ≠ 0)

theorem velocity_interval_memLp (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ))
    (a b : ℝ) :
    MemLp (Function.uncurry (velocity v)) 2
      ((volume.restrict (Icc a b)).prod μ) :=
  velocity_memLp v _ ((Lp.memLp v).mono_measure Measure.restrict_le_self)

/-- The raw path is the literal pointwise time integral of the same raw
velocity, with the chosen representative of the initial spatial class. -/
def path (A₀ : Lp V 2 μ) (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ))
    (t : ℝ) (x : X) : V := A₀ x + ∫ u in 0..t, velocity v u x

omit [CompleteSpace V] [SecondCountableTopology V] [IsFiniteMeasure μ] in
theorem path_initial (A₀ : Lp V 2 μ) (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ))
    (x : X) : path A₀ v 0 x = A₀ x := by simp [path]

omit [CompleteSpace V] [SecondCountableTopology V] [IsFiniteMeasure μ] in
theorem path_primitive (A₀ : Lp V 2 μ) (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ))
    (t : ℝ) (x : X) :
    path A₀ v t x - A₀ x = ∫ u in 0..t, velocity v u x := by simp [path]

/-- Bochner integration in spatial L2 agrees almost everywhere with the
actual pointwise time integral. The statement is at each fixed time. -/
theorem integral_ae (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    (fun x => (∫ u in 0..t, v u : Lp V 2 μ) x) =ᵐ[μ]
      fun x => ∫ u in 0..t, velocity v u x := by
  have hvI : IntegrableOn (fun u => v u) (Icc 0 t) :=
    integrableOn_Lp_of_measure_ne_top v (by norm_num) measure_Icc_lt_top.ne
  have hvInt : IntervalIntegrable (fun u => v u) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hvI
  have hw := (velocity_interval_memLp v 0 t).integrable (by norm_num)
  have hraw : Integrable (fun x => ∫ u in Icc 0 t, velocity v u x) μ :=
    hw.integral_prod_right
  have hclass : Integrable (fun x => (∫ u in 0..t, v u : Lp V 2 μ) x) μ :=
    (Lp.memLp _).integrable (by norm_num)
  have he : (fun x => (∫ u in 0..t, v u : Lp V 2 μ) x) =ᵐ[μ]
      fun x => ∫ u in Icc 0 t, velocity v u x := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hclass hraw
    intro E hE hμE
    let L : Lp V 2 μ →L[ℝ] V :=
      WeakTimeDerivative.setIntegralL μ E hE hμE.ne
    have hL (f : Lp V 2 μ) : L f = ∫ x in E, f x ∂μ :=
      WeakTimeDerivative.setIntegralL_apply μ E hE hμE.ne f
    have hwE : Integrable (Function.uncurry (velocity v))
        ((volume.restrict (Icc 0 t)).prod (μ.restrict E)) := by
      have hh := hw.integrableOn (s := univ ×ˢ E)
      simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hh
    calc
      _ = L (∫ u in 0..t, v u) := (hL _).symm
      _ = ∫ u in 0..t, L (v u) := (L.intervalIntegral_comp_comm hvInt).symm
      _ = ∫ u in Icc 0 t, ∫ x in E, velocity v u x ∂μ := by
        rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
        apply setIntegral_congr_fun measurableSet_Icc
        intro u _
        dsimp only
        rw [hL]
        exact integral_congr_ae (ae_restrict_of_ae (velocity_ae v u).symm)
      _ = _ := integral_integral_swap hwE
  refine he.trans ?_
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]

omit [CompleteSpace V] [SecondCountableTopology V] [IsFiniteMeasure μ] in
private theorem primitive_joint (w : ℝ → X → V)
    (hw : StronglyMeasurable (Function.uncurry w)) :
    StronglyMeasurable (fun p : ℝ × X => ∫ u in 0..p.1, w u p.2) := by
  have hθ : Measurable (fun p : (ℝ × X) × ℝ => (p.2, p.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm := hw.comp_measurable hθ
  have hplus : StronglyMeasurable
      (fun p : ℝ × X => ∫ u in Ioc 0 p.1, w u p.2) := by
    have hset : MeasurableSet {p : (ℝ × X) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have hi := (hm.indicator hset).integral_prod_right' (ν := (volume : Measure ℝ))
    convert hi using 1
    funext p
    change (∫ u in Ioc 0 p.1, w u p.2) =
      ∫ u, (Ioc 0 p.1).indicator (fun u => w u p.2) u
    exact (integral_indicator measurableSet_Ioc).symm
  have hminus : StronglyMeasurable
      (fun p : ℝ × X => ∫ u in Ioc p.1 0, w u p.2) := by
    have hset : MeasurableSet {p : (ℝ × X) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ 0} :=
      (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hi := (hm.indicator hset).integral_prod_right' (ν := (volume : Measure ℝ))
    convert hi using 1
    funext p
    change (∫ u in Ioc p.1 0, w u p.2) =
      ∫ u, (Ioc p.1 0).indicator (fun u => w u p.2) u
    exact (integral_indicator measurableSet_Ioc).symm
  exact hplus.sub hminus

omit [IsFiniteMeasure μ] in
/-- The raw primitive path is jointly strongly measurable as well. -/
theorem path_joint (A₀ : Lp V 2 μ) (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ)) :
    StronglyMeasurable (Function.uncurry (path A₀ v)) := by
  have hp := primitive_joint (velocity v) (velocity_joint v)
  have ha := (Lp.stronglyMeasurable A₀).comp_measurable
    (show Measurable (fun p : ℝ × X => p.2) from measurable_snd)
  exact ha.add hp

/-- The constructed raw path represents the given spatial L2 primitive
at every time, including the endpoints. -/
theorem path_ae {T : ℝ} {A : ℝ → Lp V 2 μ} (A₀ : Lp V 2 μ)
    (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ))
    (hp : ∀ t ∈ Icc 0 T, A t - A₀ = ∫ u in 0..t, v u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : path A₀ v t =ᵐ[μ] A t := by
  have he : A t = A₀ + ∫ u in 0..t, v u :=
    (eq_add_of_sub_eq (hp t ht)).trans (add_comm _ _)
  filter_upwards [integral_ae v ht.1, Lp.coeFn_add A₀ (∫ u in 0..t, v u)] with x hx hy
  dsimp only [path]
  change (A₀ + ∫ u in 0..t, v u) x = A₀ x + (∫ u in 0..t, v u : Lp V 2 μ) x at hy
  rw [← hx, ← hy, ← he]

/-- One full spatial measure set carries both time-L2 regularity and
continuous raw primitive paths. The time primitive identity holds there
simultaneously at every time. -/
theorem ae_time_regular {T : ℝ} (hT : 0 ≤ T) (A₀ : Lp V 2 μ)
    (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂μ,
      MemLp (fun t => velocity v t x) 2 (volume.restrict (Icc 0 T)) ∧
      ContinuousOn (fun t => path A₀ v t x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, path A₀ v t x - path A₀ v 0 x =
        ∫ u in 0..t, velocity v u x := by
  have hm := (velocity_joint v).aestronglyMeasurable
    (μ := (volume.restrict (Icc 0 T)).prod μ)
  have hi := (memLp_two_iff_integrable_sq_norm hm).mp (velocity_interval_memLp v 0 T)
  filter_upwards [hi.prod_left_ae] with x hx
  have hxmem : MemLp (fun t => velocity v t x) 2 (volume.restrict (Icc 0 T)) :=
    (memLp_two_iff_integrable_sq_norm
      ((velocity_joint v).of_uncurry_right.aestronglyMeasurable)).mpr hx
  have hxi : IntegrableOn (fun t => velocity v t x) (Icc 0 T) :=
    hxmem.integrable (by norm_num)
  have hxu : IntegrableOn (fun t => velocity v t x) (uIcc 0 T) := by
    rwa [uIcc_of_le hT]
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := 0) (b := T) hxu
  rw [uIcc_of_le hT] at hc
  refine ⟨hxmem, continuousOn_const.add hc, ?_⟩
  intro t _
  rw [path_initial]
  exact path_primitive A₀ v t x

omit [SecondCountableTopology V] [IsFiniteMeasure μ] in
/-- The literal weak time derivative follows from a primitive with an
interval-L2 velocity, by its actual global zero extension. -/
theorem weak_derivative_of_primitive {T : ℝ} (hT : 0 ≤ T) {B w : ℝ → V} {B₀ : V}
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hp : ∀ t ∈ Icc 0 T, B t - B₀ = ∫ u in 0..t, w u) :
    Model.HasWeakTimeDerivative B w T := by
  let z := RestrictedWeakTimePrimitive.velocity hw
  have hpz : ∀ t ∈ Icc 0 T, B t - B₀ = ∫ u in 0..t, z u := by
    intro t ht
    rw [hp t ht, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    exact ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) t ⊆ Icc 0 T from fun _ hu => ⟨hu.1.le, hu.2.trans ht.2⟩)
      (RestrictedWeakTimePrimitive.velocity_ae hw).symm
  have hz := PrimitiveWeakDerivative.hasWeakTimeDerivative_of_primitive hT z hpz
  intro q η hη
  rw [hz q η hη]
  congr 1
  apply integral_congr_ae
  filter_upwards [RestrictedWeakTimePrimitive.velocity_ae hw] with t ht
  rw [show z t = w t from ht]

/-- On one full spatial measure set, the raw primitive has the literal
weak time derivative given by the same raw space--time velocity. -/
theorem ae_time_weak_derivative {T : ℝ} (hT : 0 ≤ T) (A₀ : Lp V 2 μ)
    (v : Lp (Lp V 2 μ) 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂μ, Model.HasWeakTimeDerivative
      (fun t => path A₀ v t x) (fun t => velocity v t x) T := by
  filter_upwards [ae_time_regular hT A₀ v] with x hx
  exact weak_derivative_of_primitive hT hx.1 hx.2.2

end
end YangMillsUniqueness.PointwiseBochnerPrimitive
