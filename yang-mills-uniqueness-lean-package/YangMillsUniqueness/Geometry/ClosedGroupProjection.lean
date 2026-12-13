import YangMillsUniqueness.Geometry.ClosedGroupNearest

/-!
# Analytic nearest-point projection near every group element

The actual compact minimizer selection agrees locally with a translated
analytic tubular coordinate. Its derivative at each group element is the
Frobenius tangent projection, with operator norm at most one. This is
local regularity near the group; no global selection regularity is used.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup

noncomputable section
open Function Filter Set NormedSpace Submodule
open scoped Topology InnerProductSpace ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

def nearestPoint (X : MatrixFiber rank) : G.Point := (G.nearest_exists X).choose

theorem nearestPoint_nearest (X : MatrixFiber rank) : G.Nearest (G.nearestPoint X) X :=
  (G.nearest_exists X).choose_spec

def nearestProjection (X : MatrixFiber rank) : MatrixFiber rank := G.mat (G.nearestPoint X)

theorem nearestProjection_mem (X : MatrixFiber rank) : G.nearestProjection X ∈ G.carrier :=
  G.mat_mem _

@[simp] theorem nearestPoint_self (u : G.Point) : G.nearestPoint (G.mat u) = u := by
  apply G.mat_injective
  have h := G.nearestPoint_nearest (G.mat u) u
  rw [sub_self, norm_zero] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm

@[simp] theorem nearestProjection_self (u : G.Point) : G.nearestProjection (G.mat u) = G.mat u := by
  rw [nearestProjection, nearestPoint_self]

theorem nearestProjection_local (u : G.Point) :
    G.nearestProjection =ᶠ[𝓝 (G.mat u)] fun X => G.mat u*G.mat (G.focus (G.mat u⁻¹*X)) := by
  have hc : Continuous (fun X : MatrixFiber rank => G.mat u⁻¹*X) := continuous_const.mul continuous_id
  have ht : Tendsto (fun X => G.mat u⁻¹*X) (𝓝 (G.mat u)) (𝓝 1) := by
    simpa only [← G.mat_mul, inv_mul_cancel, G.mat_one] using hc.tendsto (G.mat u)
  filter_upwards [ht.eventually G.nearest_is_focus] with X hX
  have hn := (G.nearest_left u⁻¹ (G.nearestPoint X) X).mpr (G.nearestPoint_nearest X)
  have he := congrArg (fun v : G.Point => u*v) (hX _ hn)
  simp only [mul_inv_cancel_left] at he
  change G.mat (G.nearestPoint X) = _
  rw [he, G.mat_mul]

def projectionDerivative (u : G.Point) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  (ContinuousLinearMap.mul ℝ (MatrixFiber rank) (G.mat u)).comp
    (G.lie.starProjection.comp (ContinuousLinearMap.mul ℝ (MatrixFiber rank) (G.mat u⁻¹)))

@[simp] theorem projectionDerivative_apply (u : G.Point) (V : MatrixFiber rank) :
    G.projectionDerivative u V = G.mat u*G.lie.starProjection (MatrixFiber.transpose (G.mat u)*V) := rfl

theorem nearestProjection_derivative (u : G.Point) :
    HasStrictFDerivAt G.nearestProjection (G.projectionDerivative u) (G.mat u) := by
  let L := ContinuousLinearMap.mul ℝ (MatrixFiber rank) (G.mat u)
  let R := ContinuousLinearMap.mul ℝ (MatrixFiber rank) (G.mat u⁻¹)
  have hr : R (G.mat u) = 1 := by
    change G.mat u⁻¹*G.mat u = 1
    rw [← G.mat_mul, inv_mul_cancel, G.mat_one]
  have hf : HasStrictFDerivAt (fun X => G.mat (G.focus X)) G.lie.starProjection (R (G.mat u)) := by
    rw [hr]
    exact G.focus_derivative
  have h := L.hasStrictFDerivAt.comp (G.mat u) (hf.comp (G.mat u) R.hasStrictFDerivAt)
  change HasStrictFDerivAt (fun X => G.mat u*G.mat (G.focus (G.mat u⁻¹*X)))
    (G.projectionDerivative u) (G.mat u) at h
  exact h.congr_of_eventuallyEq (G.nearestProjection_local u).symm

theorem nearestProjection_diff (u : G.Point) : ContDiffAt ℝ ω G.nearestProjection (G.mat u) := by
  let L := ContinuousLinearMap.mul ℝ (MatrixFiber rank) (G.mat u)
  let R := ContinuousLinearMap.mul ℝ (MatrixFiber rank) (G.mat u⁻¹)
  have hr : R (G.mat u) = 1 := by
    change G.mat u⁻¹*G.mat u = 1
    rw [← G.mat_mul, inv_mul_cancel, G.mat_one]
  have hf : ContDiffAt ℝ ω (fun X => G.mat (G.focus X)) (R (G.mat u)) := by
    rw [hr]
    exact G.focus_diff
  have h := L.contDiff.contDiffAt.comp (G.mat u) (hf.comp (G.mat u) R.contDiff.contDiffAt)
  change ContDiffAt ℝ ω (fun X => G.mat u*G.mat (G.focus (G.mat u⁻¹*X))) (G.mat u) at h
  exact h.congr_of_eventuallyEq (G.nearestProjection_local u)

theorem norm_projectionDerivative_le (u : G.Point) : ‖G.projectionDerivative u‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro V
  rw [projectionDerivative_apply, Gauge.norm_left_mul_orthogonal _ _ (G.transpose_mul_mat u), one_mul]
  exact (G.lie.norm_starProjection_apply_le _).trans_eq
    (Gauge.norm_left_mul_orthogonal _ _ (G.mat_mul_transpose u))

theorem projectionDerivative_mem_lie (u : G.Point) (V : MatrixFiber rank) :
    MatrixFiber.transpose (G.mat u)*G.projectionDerivative u V ∈ G.lie := by
  rw [projectionDerivative_apply, ← mul_assoc, G.transpose_mul_mat, one_mul]
  exact G.lie.starProjection_apply_mem _

theorem projectionDerivative_fixed (u : G.Point) (V : MatrixFiber rank)
    (hV : MatrixFiber.transpose (G.mat u)*V ∈ G.lie) : G.projectionDerivative u V = V := by
  rw [projectionDerivative_apply, starProjection_eq_self_iff.mpr hV, ← mul_assoc,
    G.mat_mul_transpose, one_mul]

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
