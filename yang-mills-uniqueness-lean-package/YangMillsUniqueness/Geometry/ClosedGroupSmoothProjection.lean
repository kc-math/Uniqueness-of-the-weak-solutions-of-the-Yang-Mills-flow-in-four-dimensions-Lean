import YangMillsUniqueness.Geometry.ClosedGroupProjection
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# A constructed bounded-derivative extension of group projection

Compactness and smooth Urysohn separation supply a compact cutoff in the
actual regularity neighborhood of nearest-point projection. The resulting
ambient C1 map fixes the group and has its actual tangent projection as
derivative at each group point. A global derivative bound follows from
compact support. This supplies genuine data to the weak chain rule.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold NNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

private theorem exists_compact_cutoff (U : Set (MatrixFiber rank)) (hU : IsOpen U)
    (hGU : G.carrier ⊆ U) :
    ∃ φ : MatrixFiber rank → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ u : G.Point, φ =ᶠ[𝓝 (G.mat u)] fun _ => 1 := by
  obtain ⟨k, hk, hkclosed, hGk, hkU⟩ := exists_compact_closed_between G.isCompact_carrier hU hGU
  obtain ⟨φ, hφone, hφzero, _hrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) (𝓘(ℝ, MatrixFiber rank)) G.closed hGk
  have hs : tsupport (φ : MatrixFiber rank → ℝ) ⊆ k := by
    apply closure_minimal _ hkclosed
    intro X hX
    by_contra hnot
    exact hX (hφzero X hnot)
  refine ⟨φ, φ.contMDiff.contDiff, hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hkU, ?_⟩
  intro u
  exact hφone.filter_mono (nhds_le_nhdsSet u.2)

/-- The ambient map and all its analytic properties are constructed.
No retraction, cutoff, chain rule or derivative bound is supplied. -/
theorem exists_projection_extension :
    ∃ (F : MatrixFiber rank → MatrixFiber rank) (K : ℝ≥0),
      ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ (∀ X, ‖fderiv ℝ F X‖ ≤ (K : ℝ)) ∧
      ∀ u : G.Point, F (G.mat u) = G.mat u ∧ HasFDerivAt F (G.projectionDerivative u) (G.mat u) := by
  let U : Set (MatrixFiber rank) := {X | ContDiffAt ℝ 1 G.nearestProjection X}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro X hX
    change ContDiffAt ℝ 1 G.nearestProjection X at hX
    exact hX.eventually (by norm_num)
  have hGU : G.carrier ⊆ U := by
    intro X hX
    change ContDiffAt ℝ 1 G.nearestProjection X
    exact (G.nearestProjection_diff (⟨X, hX⟩ : G.Point)).of_le (by simp)
  obtain ⟨φ, hφ, hcompact, hsupp, hone⟩ := G.exists_compact_cutoff U hU hGU
  let F := fun X : MatrixFiber rank => φ X • G.nearestProjection X
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro X
    by_cases hX : X ∈ tsupport φ
    · exact ((hφ.of_le (by simp)).contDiffAt).smul (hsupp hX)
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hX] with Y hY
      change φ Y • G.nearestProjection Y = 0
      rw [image_eq_zero_of_notMem_tsupport hY, zero_smul]
  have hFc : HasCompactSupport F := hcompact.smul_right
  obtain ⟨C, hC⟩ := (hFc.fderiv ℝ).exists_bound_of_continuous (hF.continuous_fderiv (by simp))
  let K : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC 0)⟩
  refine ⟨F, K, hF, hFc, hC, ?_⟩
  intro u
  have heq : F =ᶠ[𝓝 (G.mat u)] G.nearestProjection := by
    filter_upwards [hone u] with X hX
    change φ X • G.nearestProjection X = G.nearestProjection X
    rw [hX, one_smul]
  refine ⟨?_, ((G.nearestProjection_derivative u).congr_of_eventuallyEq heq.symm).hasFDerivAt⟩
  exact heq.eq_of_nhds.trans (G.nearestProjection_self u)

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
