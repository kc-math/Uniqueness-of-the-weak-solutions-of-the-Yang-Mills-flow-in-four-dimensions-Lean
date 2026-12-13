import YangMillsUniqueness.Analysis.DiscreteGaugeCompactness
import YangMillsUniqueness.Analysis.ClosedTargetLimit
import YangMillsUniqueness.Geometry.MatrixFiber
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-target-valued limits of actual discrete affine gauge paths

The affine paths themselves need not be group valued. At each time, finite
cell coverage chooses a prescribed node whose squared distance from the
actual path is bounded by mesh times the exact discrete energy. Physical
velocity estimates bound that energy uniformly. The mesh tends to zero,
so the group-valued node sequence has the same strong L2 limit.

The final theorem combines actual Arzela--Ascoli subsequence extraction
with closed-target preservation at every time. Spatial precompactness of
the node fields remains the explicit Rellich input. The conclusion is
`for every time, almost every spatial point`; no common null set for all
times is asserted. No convergence or group-valuedness premise is imposed
on the affine interpolations.
-/

namespace YangMillsUniqueness.DiscreteGroupLimit
noncomputable section
open Set Filter MeasureTheory Geometry
open scoped Topology BigOperators ENNReal

section Approximation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The nearby target candidate is an actual node selected by cell coverage.
Its error is derived from the proved global interpolation energy. -/
theorem exists_nearby_node_sq_error_le
    (time : ℕ → ℝ) (S : ℕ → E) {n : ℕ} (htime : StrictMono time) (hn : 0 < n)
    {mesh t : ℝ} (hmesh : ∀ j < n, time (j + 1) - time j ≤ mesh)
    (ht : t ∈ Icc (time 0) (time n)) :
    ∃ j < n, ‖S j - DiscreteInterpolation.path time S n t‖ ^ 2 ≤
      mesh * (∑ k ∈ Finset.range n, ‖S (k + 1) - S k‖ ^ 2 / (time (k + 1) - time k)) := by
  obtain ⟨j, hj, hcell⟩ := DiscreteGaugeCompactness.exists_partition_cell time hn ht
  have he : 0 ≤ ∑ k ∈ Finset.range n,
      ‖S (k + 1) - S k‖ ^ 2 / (time (k + 1) - time k) := by
    apply Finset.sum_nonneg
    intro k _
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (htime (Nat.lt_succ_self k))).le
  have hb := DiscreteInterpolation.path_increment_sq_le_energy time S n htime hcell.1
  rw [DiscreteInterpolation.path_node time S n htime hj.le] at hb
  have hlen : t - time j ≤ mesh := by linarith [hcell.2, hmesh j hj]
  refine ⟨j, hj, ?_⟩
  rw [norm_sub_rev (S j) (DiscreteInterpolation.path time S n t)]
  exact hb.trans (mul_le_mul_of_nonneg_right hlen he)

end Approximation

section Energy
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exact discrete energy is bounded by the physical forcing energy.
This is the finite-sum form needed in the vanishing mesh error. -/
theorem discrete_energy_le_physical_energy
    {F : ℝ → V} {time : ℕ → ℝ} {A : ℕ → V} {S : ℕ → E} {n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (htime : StrictMono time)
    (hF : ∀ j < n, MemLp F 2 (volume.restrict (Icc (time j) (time (j + 1)))))
    (hinc : ∀ j < n, A (j + 1) - A j = ∫ u in time j..time (j + 1), F u)
    (hstability : ∀ j < n, ‖S (j + 1) - S j‖ ≤ C * ‖A (j + 1) - A j‖) :
    (∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ ^ 2 / (time (j + 1) - time j)) ≤
      C ^ 2 * ∫ u in time 0..time n, ‖F u‖ ^ 2 := by
  have h := DiscreteGaugeEnergy.sum_segment_energy_le hC
    (fun j _ => htime (Nat.lt_succ_self j)) hF hinc hstability
  have heq : (∑ j ∈ Finset.range n,
      ∫ _u in time j..time (j + 1),
        ‖(time (j + 1) - time j)⁻¹ • (S (j + 1) - S j)‖ ^ 2) =
      ∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ ^ 2 / (time (j + 1) - time j) := by
    apply Finset.sum_congr rfl
    intro j _
    exact DiscreteGaugeEnergy.segment_energy (htime (Nat.lt_succ_self j)) (S j) (S (j + 1))
  rwa [heq] at h

end Energy

section MatrixLimit
variable {X V : Type*} [MeasurableSpace X] (μ : Measure X) {rank : ℕ}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Actual discrete paths have a continuous strong-L2 subsequential limit
that is almost everywhere in the closed matrix target at every time.
The common initial value is retained. The only spatial compactness input
is a compact set containing all node fields. -/
theorem exists_group_valued_path_limit
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 μ)
    (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j + 1) - A m j = ∫ u in time m j..time m (j + 1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j + 1) - S m j‖ ≤ C * ‖A m (j + 1) - A m j‖)
    {K : Set (Lp (MatrixFiber rank) 2 μ)} (hK : IsCompact K)
    (hnodeK : ∀ m j, j ≤ N m → S m j ∈ K)
    {G : Set (MatrixFiber rank)} (hG : IsClosed G)
    (hnodeG : ∀ m j, j ≤ N m → ∀ᵐ x ∂μ, S m j x ∈ G)
    (mesh : ℕ → ℝ)
    (hmesh : ∀ m j, j < N m → time m (j + 1) - time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0))
    (S₀ : Lp (MatrixFiber rank) 2 μ) (hinitial : ∀ m, S m 0 = S₀) :
    ∃ f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μ), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ z, (∀ m, S m (N m) = z) → f ⟨T, hT.le, le_rfl⟩ = z) ∧
      ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂μ, f t x ∈ G := by
  obtain ⟨f, φ, hφ, hlim, hf0, hfT, _hfK⟩ :=
    DiscreteGaugeCompactness.exists_path_subsequence_of_compact_nodes hT hC time S A N
      htime hstart hfinish F hF hinc hstability hK hnodeK S₀ hinitial
  have hN (m : ℕ) : 0 < N m := by
    by_contra h
    have hn : N m = 0 := by omega
    have he : T = 0 := by rw [← hfinish m, hn, hstart m]
    exact hT.ne' he
  have hmesh0 (m : ℕ) : 0 ≤ mesh m :=
    (sub_pos.mpr (htime m (Nat.lt_succ_self 0))).le.trans (hmesh m 0 (hN m))
  have hlocal (m j : ℕ) (hj : j < N m) :
      MemLp F 2 (volume.restrict (Icc (time m j) (time m (j + 1)))) := by
    apply hF.mono_measure
    apply Measure.restrict_mono_set
    apply Icc_subset_Icc
    · rw [← hstart m]
      exact (htime m).monotone (Nat.zero_le j)
    · rw [← hfinish m]
      exact (htime m).monotone (Nat.succ_le_of_lt hj)
  let M : ℝ := C ^ 2 * ∫ u in 0..T, ‖F u‖ ^ 2
  have henergy (m : ℕ) :
      (∑ j ∈ Finset.range (N m), ‖S m (j + 1) - S m j‖ ^ 2 / (time m (j + 1) - time m j)) ≤ M := by
    simpa only [M, hstart m, hfinish m] using
      discrete_energy_le_physical_energy hC (htime m) (hlocal m) (hinc m) (hstability m)
  refine ⟨f, φ, hφ, hlim, hf0, hfT, ?_⟩
  intro t
  have hnear (m : ℕ) : ∃ j < N m,
      ‖S m j - DiscreteInterpolation.path (time m) (S m) (N m) t‖ ^ 2 ≤ mesh m * M := by
    obtain ⟨j, hj, herr⟩ := exists_nearby_node_sq_error_le (time m) (S m)
      (htime m) (hN m) (hmesh m) (show (t : ℝ) ∈ Icc (time m 0) (time m (N m)) by
        simpa only [hstart m, hfinish m] using t.property)
    exact ⟨j, hj, herr.trans (mul_le_mul_of_nonneg_left (henergy m) (hmesh0 m))⟩
  choose j hj herr using hnear
  let step : ℕ → Lp (MatrixFiber rank) 2 μ := fun m => S (φ m) (j (φ m))
  have hstep (m : ℕ) : ∀ᵐ x ∂μ, step m x ∈ G := hnodeG (φ m) (j (φ m)) (hj (φ m)).le
  have herror : Tendsto (fun m => Real.sqrt (mesh (φ m) * M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul, Real.sqrt_zero] using
      ((hmeshlim.comp hφ.tendsto_atTop).mul_const M).sqrt
  exact ClosedTargetLimit.ae_mem_of_nearby_target_bound hG hstep (hlim.tendsto_at t)
    (fun m => Real.le_sqrt_of_sq_le (herr (φ m))) herror

end MatrixLimit
end
end YangMillsUniqueness.DiscreteGroupLimit
