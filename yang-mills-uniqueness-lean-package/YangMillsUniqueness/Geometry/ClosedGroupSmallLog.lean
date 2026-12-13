import YangMillsUniqueness.Geometry.ClosedGroupChart
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Small ambient exponential coordinates of actual group points lie in the Lie algebra

The actual matrix exponential is locally injective at zero by its strict
identity derivative. A sufficiently small ambient matrix whose exponential
belongs to the given closed orthogonal group must equal the already
constructed Lie logarithm of that group point. No branch or Lie-membership
assumption is imposed on that matrix.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup
noncomputable section
open Filter Set NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 2
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

local instance : NormedAlgebra ℚ (MatrixFiber rank) :=
  NormedAlgebra.restrictScalars ℚ ℝ (MatrixFiber rank)

theorem eventually_exp_mem_lie :
    ∀ᶠ X : MatrixFiber rank in 𝓝 0, exp X ∈ G.carrier → X ∈ G.lie := by
  have hf : HasStrictFDerivAt (exp : MatrixFiber rank → MatrixFiber rank)
      (ContinuousLinearMap.id ℝ (MatrixFiber rank)) 0 := by
    simpa only [ContinuousLinearMap.one_def] using
      (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := MatrixFiber rank))
  let L : MatrixFiber rank → MatrixFiber rank :=
    hf.localInverse (exp) (ContinuousLinearEquiv.refl ℝ (MatrixFiber rank)) 0
  have hleft : ∀ᶠ X : MatrixFiber rank in 𝓝 0, L (exp X) = X :=
    hf.eventually_left_inverse (f' := ContinuousLinearEquiv.refl ℝ (MatrixFiber rank))
  have hexp : Tendsto (exp : MatrixFiber rank → MatrixFiber rank) (𝓝 0) (𝓝 1) := by
    simpa only [exp_zero] using (exp_continuous (𝔸 := MatrixFiber rank)).tendsto 0
  have hplog : Tendsto G.plog (𝓝 1) (𝓝 0) := by
    simpa only [G.plog_one] using G.plog_diff.continuousAt.tendsto
  have hnear : Tendsto (fun X : MatrixFiber rank => (G.plog (exp X) : MatrixFiber rank))
      (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,map_zero, Submodule.subtypeL_apply] using
      (G.lie.subtypeL.continuous.tendsto (0 : G.lie)).comp (hplog.comp hexp)
  filter_upwards [hleft,hnear.eventually hleft,hexp.eventually G.plog_right] with X hX hP hQ
  intro hmem
  have he : exp (G.plog (exp X) : MatrixFiber rank) = exp X := hQ hmem
  have hlog : (G.plog (exp X) : MatrixFiber rank) = X := by
    calc
      _ = L (exp (G.plog (exp X) : MatrixFiber rank)) := hP.symm
      _ = L (exp X) := congrArg L he
      _ = X := hX
  exact hlog ▸ (G.plog (exp X)).property

theorem exists_exp_mem_lie_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : MatrixFiber rank, ‖X‖ < δ → exp X ∈ G.carrier → X ∈ G.lie := by
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp G.eventually_exp_mem_lie
  exact ⟨δ,hδ,fun X hX => hnear (by simpa only [dist_zero_right] using hX)⟩

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
