import YangMillsUniqueness.Analysis.WeakTimeDerivative
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Strong Banach images of actual weak Hilbert limits

Dual separation identifies a strong L1 product limit with the image of
the retained weak L2 limit. The source convergence is the actual Hilbert
pairing convergence, not an assumed weak topology on L1. A second lemma
passes sharp norm bounds to the same weak limit.
-/

namespace YangMillsUniqueness.WeakBanachImage

noncomputable section
open Filter
open scoped Topology
variable {H F ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem image_eq_of_weak_and_strong (L : H →L[ℝ] F) {l : Filter ι} [NeBot l]
    {u : ι → H} {v : H} {y : F}
    (hw : ∀ Z : H, Tendsto (fun n => inner ℝ (u n) Z) l (𝓝 (inner ℝ v Z)))
    (hs : Tendsto (fun n => L (u n)) l (𝓝 y)) : y = L v := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro φ
  have hφ := WeakTimeDerivative.map_weak_limit (φ.comp L) hw (1 : ℝ)
  have hp : Tendsto (fun n => φ (L (u n))) l (𝓝 (φ (L v))) := by simpa using hφ
  exact tendsto_nhds_unique ((φ.continuous.tendsto y).comp hs) hp

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace H] in
theorem norm_le_of_weak_limit {l : Filter ι} [NeBot l] {u : ι → H} {v : H} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ᶠ n in l, ‖u n‖ ≤ M)
    (hw : ∀ Z : H, Tendsto (fun n => inner ℝ (u n) Z) l (𝓝 (inner ℝ v Z))) : ‖v‖ ≤ M := by
  have hi : inner ℝ v v ≤ M*‖v‖ := le_of_tendsto (hw v) (hb.mono fun n hn =>
    (real_inner_le_norm (u n) v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v)))
  rw [real_inner_self_eq_norm_sq] at hi
  by_cases hz : ‖v‖ = 0
  · simpa only [hz] using hM
  · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hz)
    nlinarith

end
end YangMillsUniqueness.WeakBanachImage
