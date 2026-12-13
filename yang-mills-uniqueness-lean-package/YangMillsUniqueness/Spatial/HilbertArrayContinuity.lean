import YangMillsUniqueness.Spatial.HilbertArrayLp

/-! Strong component limits assemble into genuine Euclidean Lp array limits. -/

namespace YangMillsUniqueness.Spatial.HilbertArrayLp

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
variable {ι Ω V J : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem tendsto_assemble {l : Filter J} {q : J → ι → Lp V p μ} {q₀ : ι → Lp V p μ}
    (hq : ∀ i, Tendsto (fun n => q n i) l (𝓝 (q₀ i))) :
    Tendsto (fun n => assemble μ p (q n)) l (𝓝 (assemble μ p q₀)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn (i : ι) := tendsto_iff_norm_sub_tendsto_zero.mp (hq i)
  have hs : Tendsto (fun n => ∑ i, ‖q n i-q₀ i‖) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hn i)
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hs
  simpa only [assemble_sub] using norm_assemble_le_sum μ p (fun i => q n i-q₀ i)

end
end YangMillsUniqueness.Spatial.HilbertArrayLp
