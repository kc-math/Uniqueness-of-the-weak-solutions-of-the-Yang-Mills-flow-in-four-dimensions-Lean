import YangMillsUniqueness.Geometry.ClosedMatrixLie
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Normal isolation for an actual closed matrix group

Normalized logarithms of group elements approaching identity have Lie
algebra limits. A compactness argument therefore excludes nonzero small
normal logarithms. No connectedness or local chart is assumed.

Adapted from YM/Gauge/Chart.lean in OpenAI-YM-20261028, revision
3456e5e75cf8d4cd558955a5c7638fba2d68f464, Apache-2.0. The port uses the
actual real MatrixFiber and the previously constructed group Lie algebra.
See OPENAI_YM_REUSE.md and third_party_licenses/OpenAI-YM-Apache-2.0.txt.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup

noncomputable section
open Function Filter Set NormedSpace Submodule
open scoped Topology InnerProductSpace
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

local instance : NormedAlgebra ℚ (MatrixFiber rank) :=
  NormedAlgebra.restrictScalars ℚ ℝ (MatrixFiber rank)

abbrev Normal := ↥G.lieᗮ

theorem exp_neg_mem {X : MatrixFiber rank} (h : exp X ∈ G.carrier) : exp (-X) ∈ G.carrier := by
  have hprod : exp X*exp (-X) = 1 := by
    rw [← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  have he : exp (-X) = MatrixFiber.transpose (exp X) := by
    calc
      _ = (MatrixFiber.transpose (exp X)*exp X)*exp (-X) := by rw [G.left_inverse h, one_mul]
      _ = _ := by rw [mul_assoc, hprod, mul_one]
  rw [he]
  exact G.transpose_mem h

theorem direction_mem_lie (X : ℕ → MatrixFiber rank) (u : MatrixFiber rank)
    (he : ∀ n, exp (X n) ∈ G.carrier) (hn : Tendsto X atTop (𝓝 0))
    (hp : ∀ n, X n ≠ 0) (hu : Tendsto (fun n => ‖X n‖⁻¹ • X n) atTop (𝓝 u)) : u ∈ G.lie := by
  have hs (t : ℝ) (ht : 0 ≤ t) : exp (t • u) ∈ G.carrier := by
    let k n := Nat.floor (t/‖X n‖)
    let s (n : ℕ) : ℝ := (k n : ℝ)*‖X n‖
    have hb : Tendsto s atTop (𝓝 t) := by
      have hk : Tendsto (fun n => t-‖X n‖) atTop (𝓝 t) := by
        simpa only [norm_zero, sub_zero] using (tendsto_const_nhds (x := t)).sub hn.norm
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hk tendsto_const_nhds
      · intro n
        have h := (div_lt_iff₀ (norm_pos_iff.mpr (hp n))).mp (Nat.lt_floor_add_one (t/‖X n‖))
        change t-‖X n‖ ≤ (Nat.floor (t/‖X n‖) : ℝ)*‖X n‖
        linarith
      · intro n
        exact (le_div_iff₀ (norm_pos_iff.mpr (hp n))).mp (Nat.floor_le (div_nonneg ht (norm_nonneg _)))
    have h : Tendsto (fun n => exp (s n • (‖X n‖⁻¹ • X n))) atTop (𝓝 (exp (t • u))) :=
      (exp_continuous (𝔸 := MatrixFiber rank)).continuousAt.tendsto.comp (hb.smul hu)
    apply G.closed.mem_of_tendsto h
    refine Eventually.of_forall fun n => ?_
    have hscale : s n*‖X n‖⁻¹ = (k n : ℝ) := by
      unfold s
      rw [mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr (hp n)).ne', mul_one]
    rw [smul_smul, hscale, Nat.cast_smul_eq_nsmul, exp_nsmul]
    exact G.pow_mem (he n) (k n)
  intro t
  rcases le_total 0 t with ht | ht
  · exact hs t ht
  · simpa only [neg_smul, neg_neg] using G.exp_neg_mem (hs (-t) (by linarith))

/-- The normal complement contains no nonzero sufficiently small
logarithm whose exponential is in the actual closed group. -/
theorem normal_isolation : ∀ᶠ x : G.Normal in 𝓝 0, exp (x : MatrixFiber rank) ∈ G.carrier → x = 0 := by
  classical
  by_contra hh
  simp only [not_eventually, Classical.not_imp] at hh
  let S := {x : G.Normal | exp (x : MatrixFiber rank) ∈ G.carrier ∧ x ≠ 0}
  have he : (0 : G.Normal) ∈ closure S := mem_closure_iff_frequently.mpr hh
  obtain ⟨X, hX, h⟩ := mem_closure_iff_seq_limit.mp he
  let Z (n : ℕ) : G.Normal := ‖X n‖⁻¹ • X n
  have hu (n : ℕ) : Z n ∈ Metric.sphere (0 : G.Normal) 1 := by
    dsimp only [Z]
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_pos_iff.mpr (show X n ≠ 0 from (hX n).2)).ne']
  haveI : ProperSpace G.Normal := FiniteDimensional.proper ℝ _
  obtain ⟨Y, hY, b, hb, hlim⟩ := (isCompact_sphere (0 : G.Normal) 1).isSeqCompact hu
  have hl : (Y : MatrixFiber rank) ∈ G.lie := G.direction_mem_lie
    (fun n => (X (b n) : MatrixFiber rank)) Y (fun n => (hX _).1)
    ((continuous_subtype_val.tendsto _).comp (h.comp hb.tendsto_atTop))
    (fun n hx => (hX _).2 (Subtype.ext hx)) ((continuous_subtype_val.tendsto _).comp hlim)
  have hy : Y = 0 := Subtype.ext (show (Y : MatrixFiber rank) = 0 from
    (Eq.le (disjoint_iff.mp G.lie.isCompl_orthogonal.disjoint)) ⟨hl, Y.property⟩)
  simp only [hy, Metric.mem_sphere, dist_self] at hY
  norm_num at hY

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
