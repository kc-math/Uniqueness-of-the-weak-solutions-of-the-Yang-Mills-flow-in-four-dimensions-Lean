import YangMillsUniqueness.Analysis.WeakTimeEnergyPrimitive
import YangMillsUniqueness.Analysis.RestrictedWeakTimePrimitive

/-!
# Energy of a path with its literal weak time derivative

The interval L2 weak derivative first gives the actual Bochner primitive.
The Hilbert norm-squared energy identity then follows from the triangle
Fubini chain rule, with the original path and velocity at both endpoints.
This is an analytic identity; it asserts no Yang--Mills dissipation law.
-/

namespace YangMillsUniqueness.WeakTimeEnergy
noncomputable section
open MeasureTheory Set
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The actual integrable energy rate of a continuous path with interval
L2 velocity. -/
theorem integrable_pairing {T : ℝ} {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn (fun t => inner ℝ (A t) (v t)) (Icc 0 T) :=
  WeakTimeEnergyPrimitive.integrable_pairing hA
    (hv.integrable (by norm_num))

private theorem primitive_between {T : ℝ} (hT : 0 < T) {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    A t - A s = ∫ u in s..t, v u := by
  have hvI : IntegrableOn v (Icc 0 T) := hv.integrable (by norm_num)
  have hp := RestrictedWeakTimePrimitive.primitive hT hA hv hweak
  have hvs : IntervalIntegrable v volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hvI.mono_set (Icc_subset_Icc le_rfl hs.2))
  have hvt : IntervalIntegrable v volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hvI.mono_set (Icc_subset_Icc le_rfl ht.2))
  rw [← intervalIntegral.integral_interval_sub_left hvt hvs, ← hp t ht, ← hp s hs]
  abel

/-- The endpoint Hilbert energy identity for ordered endpoints. Neither
an energy derivative nor an absolute-continuity hypothesis is assumed. -/
theorem norm_sq_sub_eq_setIntegral {T : ℝ} (hT : 0 < T) {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ‖A t‖ ^ 2 - ‖A s‖ ^ 2 = 2 * ∫ u in Icc s t, inner ℝ (A u) (v u) := by
  have hvI : IntegrableOn v (Icc 0 T) := hv.integrable (by norm_num)
  apply WeakTimeEnergyPrimitive.norm_sq_sub_eq_integral_of_primitive hst
    (hvI.mono_set (Icc_subset_Icc hs.1 ht.2))
  intro u hu
  exact primitive_between hT hA hv hweak hs ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩

/-- The oriented two-endpoint Hilbert energy identity, valid for either
ordering of the endpoints and retaining the literal weak velocity. -/
theorem norm_sq_sub_eq_integral {T : ℝ} (hT : 0 < T) {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖A t‖ ^ 2 - ‖A s‖ ^ 2 = 2 * ∫ u in s..t, inner ℝ (A u) (v u) := by
  rcases le_total s t with hst | hts
  · rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
    exact norm_sq_sub_eq_setIntegral hT hA hv hweak hs ht hst
  · have h := norm_sq_sub_eq_setIntegral hT hA hv hweak ht hs hts
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hts,
      ← integral_Icc_eq_integral_Ioc]
    linarith

end
end YangMillsUniqueness.WeakTimeEnergy
