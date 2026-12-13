import YangMillsUniqueness.Analysis.WeakTimeDerivative

/-!
# Pairing a bounded weak limit with strongly convergent tests

The same weak-limit filter and velocity are retained. An explicit norm
bound controls the error caused by changing the test vector.
-/

namespace YangMillsUniqueness.WeakStrongPairing

open Filter
open scoped Topology
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem tendsto {l : Filter ι} {u z : ι → H} {v w : H} {C : ℝ}
    (hb : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hw : ∀ y : H, Tendsto (fun i => inner ℝ (u i) y) l (𝓝 (inner ℝ v y)))
    (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => inner ℝ (u i) (z i)) l (𝓝 (inner ℝ v w)) := by
  have he : Tendsto (fun i => inner ℝ (u i) (z i-w)) l (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (by
      simpa only [sub_self, norm_zero, mul_zero] using hz.sub_const w |>.norm.const_mul C)
    filter_upwards [hb] with i hi
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hsum := (hw w).add he
  simpa only [inner_sub_right, add_sub_cancel, add_zero] using hsum

end YangMillsUniqueness.WeakStrongPairing
