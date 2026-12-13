import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Compactness.Compact

/-!
# Weak limits of bounded Hilbert-space fields

Banach--Alaoglu and the actual Riesz isometry produce a weak limit of a
bounded family along a nontrivial refinement of its original filter. No
weak convergence is assumed and no sequential metrizability theorem is
needed. Already established strong limits survive the refinement. This
form is suitable for the bounded time velocities in the discrete gauge
construction, including actual Hilbert-valued L2 spaces.
-/

namespace YangMillsUniqueness.HilbertWeakCompactness
noncomputable section
open Set Filter Metric
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bounded Hilbert-space fields admit an actual weak limit of no larger
norm along a nontrivial refinement of the input filter. -/
theorem exists_weak_limit_refinement [CompleteSpace H]
    {f : Filter ι} [NeBot f] {u : ι → H} {C : ℝ}
    (hbound : ∀ᶠ i in f, ‖u i‖ ≤ C) :
    ∃ v : H, ‖v‖ ≤ C ∧ ∃ l : Filter ι, l.NeBot ∧ l ≤ f ∧
      ∀ z : H, Tendsto (fun i => inner ℝ (u i) z) l (𝓝 (inner ℝ v z)) := by
  let w : ι → WeakDual ℝ H := fun i =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u i))
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C
  have hm : map w f ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C) := by
    apply le_principal_iff.mpr
    change ∀ᶠ i in f, WeakDual.toStrongDual (w i) ∈ closedBall (0 : StrongDual ℝ H) C
    filter_upwards [hbound] with i hi
    rw [mem_closedBall, dist_eq_norm]
    change ‖InnerProductSpace.toDual ℝ H (u i) - 0‖ ≤ C
    simpa only [sub_zero, LinearIsometryEquiv.norm_map] using hi
  obtain ⟨ell, hell, hcl⟩ := hc.exists_mapClusterPt hm
  let l : Filter ι := comap w (𝓝 ell) ⊓ f
  have hl : l.NeBot := neBot_inf_comap_iff_map'.mpr hcl
  have ht : Tendsto w l (𝓝 ell) := tendsto_comap.mono_left inf_le_left
  let v := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ell)
  have hv : ‖v‖ ≤ C := by
    simpa only [v, LinearIsometryEquiv.norm_map, mem_preimage,
      mem_closedBall, dist_zero_right] using hell
  refine ⟨v, hv, l, hl, inf_le_right, ?_⟩
  intro z
  have he := ((WeakDual.eval_continuous z).tendsto ell).comp ht
  have hfun : ((fun x : WeakDual ℝ H => x z) ∘ w) = (fun i => inner ℝ (u i) z) := by
    funext i
    exact InnerProductSpace.toDual_apply_apply
  rw [hfun] at he
  simpa only [v, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply] using he

/-- Strong convergence of the test fields is compatible with bounded
weak convergence of the velocities. This is a real limit theorem for
the pairings used to pass the temporal equation to the limit. -/
theorem inner_tendsto_of_weak_strong
    {f : Filter ι} {u z : ι → H} {v y : H} {C : ℝ}
    (hbound : ∀ᶠ i in f, ‖u i‖ ≤ C)
    (hweak : ∀ q : H, Tendsto (fun i => inner ℝ (u i) q) f (𝓝 (inner ℝ v q)))
    (hstrong : Tendsto z f (𝓝 y)) :
    Tendsto (fun i => inner ℝ (u i) (z i)) f (𝓝 (inner ℝ v y)) := by
  have hz : Tendsto (fun i => ‖z i - y‖) f (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (hstrong.sub (tendsto_const_nhds (x := y))).norm
  have he : ∀ᶠ i in f, ‖inner ℝ (u i) (z i - y)‖ ≤ C * ‖z i - y‖ := by
    filter_upwards [hbound] with i hi
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hzero : Tendsto (fun i => inner ℝ (u i) (z i - y)) f (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) he
    simpa only [mul_zero] using tendsto_const_nhds.mul hz
  have hs := hzero.add (hweak y)
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hs

end
end YangMillsUniqueness.HilbertWeakCompactness
