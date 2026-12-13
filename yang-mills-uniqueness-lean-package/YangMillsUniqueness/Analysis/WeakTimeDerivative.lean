import YangMillsUniqueness.Analysis.HilbertWeakCompactness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Identifying the limiting time velocity

A pointwise strong limit of curves with uniformly L2-bounded velocities
is represented by a genuine Bochner primitive of an L2 velocity. The
velocity and its weak limiting filter are constructed by Banach--Alaoglu
and Riesz. Integration on a finite-measure set is constructed as a bounded
linear L2 pairing, so its weak continuity is proved rather than assumed.
The result is a concrete integral identity, not an abstract derivative
contract. A separate step identifies this velocity with the gauge product.
-/

namespace YangMillsUniqueness.WeakTimeDerivative
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {V H ι X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The actual adjoint proves weak continuity of every bounded linear map. -/
theorem map_weak_limit (L : V →L[ℝ] H) {f : Filter ι} {u : ι → V} {v : V}
    (hweak : ∀ z : V, Tendsto (fun i => inner ℝ (u i) z) f (𝓝 (inner ℝ v z)))
    (z : H) :
    Tendsto (fun i => inner ℝ (L (u i)) z) f (𝓝 (inner ℝ (L v) z)) := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using hweak (L.adjoint z)

/-- A strong image limit is identified with the image of the weak limit. -/
theorem image_eq_of_weak_and_strong (L : V →L[ℝ] H)
    {f : Filter ι} [NeBot f] {u : ι → V} {v : V} {y : H}
    (hweak : ∀ z : V, Tendsto (fun i => inner ℝ (u i) z) f (𝓝 (inner ℝ v z)))
    (hstrong : Tendsto (fun i => L (u i)) f (𝓝 y)) : y = L v := by
  apply ext_inner_right ℝ
  intro z
  exact tendsto_nhds_unique (hstrong.inner (tendsto_const_nhds (x := z)))
    (map_weak_limit L hweak z)

variable [MeasurableSpace X] (μ : Measure X)

/-- Actual Bochner integration on a finite-measure set as a bounded L2 map. -/
def setIntegralL (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    Lp H 2 μ →L[ℝ] H :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ 2 2
    (indicatorConstLp 2 hs hμs (1 : ℝ))

theorem setIntegralL_apply (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (u : Lp H 2 μ) : setIntegralL μ s hs hμs u = ∫ x in s, u x ∂μ := by
  rw [setIntegralL, ContinuousLinearMap.lpPairing_eq_integral]
  calc
    (∫ x, (ContinuousLinearMap.lsmul ℝ ℝ)
        (indicatorConstLp 2 hs hμs (1 : ℝ) x) (u x) ∂μ) =
        ∫ x, s.indicator u x ∂μ := by
      apply integral_congr_ae
      have hi : (indicatorConstLp 2 hs hμs (1 : ℝ) : X → ℝ) =ᵐ[μ]
          s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
      filter_upwards [hi] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    _ = _ := integral_indicator hs

/-- Uniformly L2-bounded genuine velocities produce a limiting velocity
with the same norm bound and the actual time-integral equation. The weak
refinement is retained for passing additional equations to this same
velocity, for example stationarity against strongly convergent tests. -/
theorem exists_L2_velocity_with_weak_limit
    {a b C : ℝ} {curves : ℕ → ℝ → H} {curve : ℝ → H} {initial : H}
    {velocity : ℕ → Lp H 2 volume}
    (hbound : ∀ n, ‖velocity n‖ ≤ C)
    (hprimitive : ∀ n t, t ∈ Icc a b →
      curves n t - initial = ∫ u in a..t, velocity n u)
    (hlimit : ∀ t ∈ Icc a b, Tendsto (fun n => curves n t) atTop (𝓝 (curve t))) :
    ∃ v : Lp H 2 volume, ‖v‖ ≤ C ∧ ∃ l : Filter ℕ,
      l.NeBot ∧ l ≤ atTop ∧
      (∀ z : Lp H 2 volume,
        Tendsto (fun n => inner ℝ (velocity n) z) l (𝓝 (inner ℝ v z))) ∧
      (∀ t ∈ Icc a b, curve t - initial = ∫ u in a..t, v u) := by
  obtain ⟨v, hv, l, hl, hlf, hweak⟩ :=
    HilbertWeakCompactness.exists_weak_limit_refinement (f := atTop) (u := velocity)
      (Eventually.of_forall hbound)
  let : NeBot l := hl
  refine ⟨v, hv, l, hl, hlf, hweak, ?_⟩
  intro t ht
  let L : Lp H 2 volume →L[ℝ] H :=
    setIntegralL volume (Ioc a t) measurableSet_Ioc measure_Ioc_lt_top.ne
  have hL (u : Lp H 2 volume) : L u = ∫ x in a..t, u x := by
    rw [setIntegralL_apply, intervalIntegral.integral_of_le ht.1]
  have heq : ∀ n, L (velocity n) = curves n t - initial := by
    intro n
    rw [hL, hprimitive n t ht]
  have hstrong : Tendsto (fun n => L (velocity n)) l (𝓝 (curve t - initial)) := by
    simp only [heq]
    exact ((hlimit t ht).mono_left hlf).sub (tendsto_const_nhds (x := initial))
  exact (image_eq_of_weak_and_strong L hweak hstrong).trans (hL v)

/-- The primitive-only consequence, when no later weak equation needs to
be passed through the retained refinement. -/
theorem exists_L2_velocity_of_primitive_limit
    {a b C : ℝ} {curves : ℕ → ℝ → H} {curve : ℝ → H} {initial : H}
    {velocity : ℕ → Lp H 2 volume}
    (hbound : ∀ n, ‖velocity n‖ ≤ C)
    (hprimitive : ∀ n t, t ∈ Icc a b →
      curves n t - initial = ∫ u in a..t, velocity n u)
    (hlimit : ∀ t ∈ Icc a b, Tendsto (fun n => curves n t) atTop (𝓝 (curve t))) :
    ∃ v : Lp H 2 volume, ‖v‖ ≤ C ∧
      ∀ t ∈ Icc a b, curve t - initial = ∫ u in a..t, v u := by
  obtain ⟨v, hv, _l, _hl, _hle, _hweak, hprim⟩ :=
    exists_L2_velocity_with_weak_limit hbound hprimitive hlimit
  exact ⟨v, hv, hprim⟩

end
end YangMillsUniqueness.WeakTimeDerivative
