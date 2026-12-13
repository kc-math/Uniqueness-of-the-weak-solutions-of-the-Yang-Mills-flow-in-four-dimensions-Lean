import YangMillsUniqueness.Spatial.ThirdSobolevGraph
import YangMillsUniqueness.Geometry.MatrixAlgebra
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Pointwise identification of a strongly convergent matrix exponential series

Actual L3 convergence extracts an almost-everywhere convergent subsequence.
When the terms are the literal matrix exponential partial sums, uniqueness
of pointwise limits identifies the same L3 class with the fibre exponential.
No pointwise convergence or integrability of the exponential is assumed.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevProductWeakSeries
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem ae_exp_of_partial_sums_tendsto
    (u v : Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (a : ℕ → Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (ha : ∀ n, a n =ᵐ[domainMeasure (ball c r)] fun x =>
      ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹) • (u x)^k)
    (hlim : Tendsto a atTop (𝓝 v)) :
    v =ᵐ[domainMeasure (ball c r)] fun x => NormedSpace.exp (u x) := by
  obtain ⟨ns,hns,hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hpoint,ae_all_iff.mpr ha] with x hx hax
  have hseries := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (u x)).tendsto_sum_nat
  have hsub := hseries.comp hns.tendsto_atTop
  have hident : (fun n => a (ns n) x) = fun n =>
      ∑ k ∈ Finset.range (ns n), ((k.factorial : ℝ)⁻¹) • (u x)^k :=
    funext fun n => hax (ns n)
  rw [hident] at hx
  exact tendsto_nhds_unique hx hsub

theorem memLp_exp_of_partial_sums_tendsto
    (u v : Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (a : ℕ → Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))
    (ha : ∀ n, a n =ᵐ[domainMeasure (ball c r)] fun x =>
      ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹) • (u x)^k)
    (hlim : Tendsto a atTop (𝓝 v)) :
    MemLp (fun x => NormedSpace.exp (u x)) 3 (domainMeasure (ball c r)) :=
  (Lp.memLp v).ae_eq (ae_exp_of_partial_sums_tendsto u v a ha hlim)

end
end YangMillsUniqueness.Spatial.ThirdSobolevProductWeakSeries
