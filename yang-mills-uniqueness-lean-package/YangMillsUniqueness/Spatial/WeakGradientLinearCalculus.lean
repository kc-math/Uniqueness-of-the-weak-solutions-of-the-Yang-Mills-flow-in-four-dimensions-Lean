import YangMillsUniqueness.Spatial.SmoothWeakGradient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual constant linear maps and finite sums commute with the full
compact-test weak derivative identity. -/

namespace YangMillsUniqueness.Spatial.WeakGradientLinearCalculus
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
variable {rank : ℕ} {U : Set Domain}

theorem map (L : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (h : WeakGradient U q D) :
    WeakGradient U (fun x => L (q x)) (fun x => WithLp.toLp 2 (fun i => L (D x i))) := by
  intro φ hφ hs hu i
  obtain ⟨hi, hj, he⟩ := h φ hφ hs hu i
  refine ⟨(L.integrable_comp hi).congr (Eventually.of_forall fun _ => map_smul L _ _),
    (L.integrable_comp hj).congr (Eventually.of_forall fun _ => map_smul L _ _), ?_⟩
  have he' := congrArg L he
  rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hj] at he'
  simpa only [map_smul, PiLp.toLp_apply] using he'

theorem sum {κ : Type*} (s : Finset κ) (q : κ → Domain → MatrixFiber rank)
    (D : κ → Domain → CoefficientFiber rank) (h : ∀ k ∈ s, WeakGradient U (q k) (D k)) :
    WeakGradient U (fun x => ∑ k ∈ s, q k x)
      (fun x => WithLp.toLp 2 (fun i => ∑ k ∈ s, D k x i)) := by
  intro φ hφ hs hu i
  have hi (k) (hk : k ∈ s) := (h k hk φ hφ hs hu i).1
  have hj (k) (hk : k ∈ s) := (h k hk φ hφ hs hu i).2.1
  simp only [PiLp.toLp_apply, Finset.smul_sum]
  refine ⟨integrable_finsetSum s hi, integrable_finsetSum s hj, ?_⟩
  rw [integral_finsetSum s hi, integral_finsetSum s hj, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk => (h k hk φ hφ hs hu i).2.2

end
end YangMillsUniqueness.Spatial.WeakGradientLinearCalculus
