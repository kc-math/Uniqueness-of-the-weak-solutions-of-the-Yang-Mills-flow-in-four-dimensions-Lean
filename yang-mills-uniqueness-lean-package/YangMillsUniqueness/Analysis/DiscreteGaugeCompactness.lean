import YangMillsUniqueness.Analysis.DiscreteInterpolation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Sequences

/-!
# Uniform subsequence compactness of the actual discrete gauge paths

The interpolation paths are the previously constructed Bochner primitives.
Their uniform one-half Holder estimate yields equicontinuity; Mathlib's
Arzela--Ascoli theorem and sequential compactness then produce a strictly
monotone subsequence converging uniformly to a continuous limit. Convergence
is a conclusion, not an interface premise.

A fixed compact set containing the spatial path values is an explicit
Rellich-type input. This module does not prove spatial Rellich compactness
or group-valuedness of the limit. Common prescribed endpoint values are
preserved by the proved uniform convergence.
-/

namespace YangMillsUniqueness.DiscreteGaugeCompactness
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction

section Metric
variable {α β ι : Type*} [PseudoMetricSpace α] [MetricSpace β]

/-- A uniform squared one-half Holder estimate gives equicontinuity without
requiring a separately supplied continuity modulus. -/
theorem equicontinuous_of_sq_dist_bound (F : ι → α → β) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i x y, dist (F i x) (F i y) ^ 2 ≤ M * dist x y) :
    Equicontinuous F := by
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hden : 0 < M + 1 := by linarith
  refine ⟨ε ^ 2 / (M + 1), div_pos (sq_pos_of_pos hε) hden, ?_⟩
  intro x y hxy i
  have hxy' := (lt_div_iff₀ hden).mp hxy
  have hb := hF i x y
  have hd := dist_nonneg (x := x) (y := y)
  have hdi := dist_nonneg (x := F i x) (y := F i y)
  nlinarith

/-- Compact spatial range plus the uniform time estimate produces an
actual uniformly convergent subsequence in the continuous-map space. -/
theorem exists_uniformly_convergent_subsequence [CompactSpace α]
    (F : ℕ → C(α, β)) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ n x y, dist (F n x) (F n y) ^ 2 ≤ M * dist x y)
    {K : Set β} (hK : IsCompact K) (hFK : ∀ n x, F n x ∈ K) :
    ∃ f : C(α, β), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ TendstoUniformly (fun n x => F (φ n) x) f atTop ∧
        ∀ x, f x ∈ K := by
  let B : ℕ → α →ᵇ β := fun n => BoundedContinuousFunction.mkOfCompact (F n)
  have hBK : ∀ (f : α →ᵇ β) (x : α), f ∈ range B → f x ∈ K := by
    intro f x hf
    obtain ⟨n, rfl⟩ := hf
    exact hFK n x
  have hequi : Equicontinuous ((↑) : range B → α → β) := by
    apply equicontinuous_of_sq_dist_bound _ hM
    intro f x y
    obtain ⟨n, hn⟩ := f.property
    rw [← hn]
    exact hF n x y
  have hcompact : IsCompact (closure (range B)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (range B) hBK hequi
  obtain ⟨b, _hb, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self (f := B) n))
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  refine ⟨b.toContinuousMap, φ, hφ, ?_, ?_⟩
  · exact hu
  · intro x
    exact hK.isClosed.mem_of_tendsto (hu.tendsto_at x) (Eventually.of_forall fun n => hFK (φ n) x)

omit [PseudoMetricSpace α] in
/-- Uniform convergence preserves any common prescribed node value,
including either endpoint of a closed time interval. -/
theorem uniform_limit_preserves_value {F : ℕ → α → β} {f : α → β}
    {φ : ℕ → ℕ} (hlim : TendstoUniformly (fun n x => F (φ n) x) f atTop)
    (x : α) (z : β) (hvalue : ∀ n, F n x = z) : f x = z := by
  apply tendsto_nhds_unique (hlim.tendsto_at x)
  simpa only [hvalue] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z))

end Metric

section Paths
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction of the actual globally continuous interpolation to the
closed time interval, as a genuine continuous map. -/
def continuousPath (T : ℝ) (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) :
    C(Icc (0 : ℝ) T, E) :=
  ⟨fun t => DiscreteInterpolation.path time S n t,
    (DiscreteInterpolation.continuous_path time S n).comp continuous_subtype_val⟩


/-- A compact set of node values has a compact set of all two-point affine
segments, even when the ambient space is infinite dimensional. -/
def segmentHull (K : Set E) : Set E :=
  (fun p : (E × E) × ℝ => p.1.1 + p.2 • (p.1.2 - p.1.1)) ''
    ((K ×ˢ K) ×ˢ Icc (0 : ℝ) 1)

/-- Only a product and a continuous image of compact sets are used. -/
theorem isCompact_segmentHull {K : Set E} (hK : IsCompact K) : IsCompact (segmentHull K) :=
  ((hK.prod hK).prod isCompact_Icc).image
    (continuous_fst.fst.add (continuous_snd.smul (continuous_fst.snd.sub continuous_fst.fst)))

/-- Every time in a finite nontrivial partition lies in a closed cell. -/
theorem exists_partition_cell (time : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Icc (time 0) (time n)) :
    ∃ j < n, t ∈ Icc (time j) (time (j + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hnt : time n ≤ t
    · exact ⟨n, Nat.lt_succ_self n, hnt, ht.2⟩
    · have hnpos : 0 < n := by
        by_contra h
        have hn0 : n = 0 := by omega
        subst n
        exact hnt ht.1
      obtain ⟨j, hj, hcell⟩ := ih hnpos ⟨ht.1, (lt_of_not_ge hnt).le⟩
      exact ⟨j, hj.trans (Nat.lt_succ_self n), hcell⟩

variable [CompleteSpace E]

/-- Compactness of the nodes suffices for compact spatial range of every
actual interpolated path. The range is not a full convex hull. -/
theorem path_mem_segmentHull (time : ℕ → ℝ) (S : ℕ → E) {n : ℕ}
    (htime : StrictMono time) (hn : 0 < n) {K : Set E}
    (hS : ∀ j ≤ n, S j ∈ K) {t : ℝ} (ht : t ∈ Icc (time 0) (time n)) :
    DiscreteInterpolation.path time S n t ∈ segmentHull K := by
  obtain ⟨j, hj, hcell⟩ := exists_partition_cell time hn ht
  have hpos : 0 < time (j + 1) - time j := sub_pos.mpr (htime (Nat.lt_succ_self j))
  refine ⟨((S j, S (j + 1)), (t - time j) / (time (j + 1) - time j)),
    ⟨⟨hS j hj.le, hS (j + 1) (Nat.succ_le_of_lt hj)⟩, ?_⟩, ?_⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr hcell.1) hpos.le,
      (div_le_one hpos).mpr (by linarith [hcell.2])⟩
  · exact (DiscreteInterpolation.path_eq_segment time S n htime hj hcell).symm

/-- Uniform physical energy and static node stability yield an actual
uniformly convergent subsequence. The compact spatial range is the only
additional compactness input. The initial value and any common terminal
value are preserved. -/
theorem exists_path_subsequence_of_physical_energy
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → E) (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j + 1) - A m j = ∫ u in time m j..time m (j + 1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j + 1) - S m j‖ ≤ C * ‖A m (j + 1) - A m j‖)
    {K : Set E} (hK : IsCompact K)
    (hrange : ∀ m (t : ℝ), t ∈ Icc 0 T → DiscreteInterpolation.path (time m) (S m) (N m) t ∈ K)
    (S₀ : E) (hinitial : ∀ m, S m 0 = S₀) :
    ∃ f : C(Icc (0 : ℝ) T, E), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ z : E, (∀ m, S m (N m) = z) → f ⟨T, hT.le, le_rfl⟩ = z) ∧
      ∀ t, f t ∈ K := by
  let P : ℕ → C(Icc (0 : ℝ) T, E) := fun m => continuousPath T (time m) (S m) (N m)
  let M : ℝ := C ^ 2 * ∫ u in 0..T, ‖F u‖ ^ 2
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg C)
    (intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _))
  have hlocal (m j : ℕ) (hj : j < N m) :
      MemLp F 2 (volume.restrict (Icc (time m j) (time m (j + 1)))) := by
    apply hF.mono_measure
    apply Measure.restrict_mono_set
    apply Icc_subset_Icc
    · rw [← hstart m]
      exact (htime m).monotone (Nat.zero_le j)
    · rw [← hfinish m]
      exact (htime m).monotone (Nat.succ_le_of_lt hj)
  have hbound (m : ℕ) (x y : Icc (0 : ℝ) T) :
      dist (P m x) (P m y) ^ 2 ≤ M * dist x y := by
    change dist (DiscreteInterpolation.path (time m) (S m) (N m) x)
      (DiscreteInterpolation.path (time m) (S m) (N m) y) ^ 2 ≤ _
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
    have h := DiscreteInterpolation.path_increment_sq_le_physical_energy hC (htime m)
      (hlocal m) (hinc m) (hstability m) (y : ℝ) (x : ℝ)
    rw [hstart m, hfinish m] at h
    simpa only [M, mul_assoc, mul_left_comm, mul_comm] using h
  obtain ⟨f, φ, hφ, hlim, hfK⟩ := exists_uniformly_convergent_subsequence P hM hbound hK
    (fun m t => hrange m t t.property)
  refine ⟨f, φ, hφ, hlim, ?_, ?_, hfK⟩
  · refine uniform_limit_preserves_value (F := fun m t => P m t) (φ := φ)
      (f := fun t => f t) hlim (⟨0, le_rfl, hT.le⟩ : Icc (0 : ℝ) T) S₀ ?_
    intro m
    change DiscreteInterpolation.path (time m) (S m) (N m) 0 = S₀
    rw [← hstart m, DiscreteInterpolation.path_node (time m) (S m) (N m) (htime m) (Nat.zero_le (N m)), hinitial m]
  · intro z hz
    refine uniform_limit_preserves_value (F := fun m t => P m t) (φ := φ)
      (f := fun t => f t) hlim (⟨T, hT.le, le_rfl⟩ : Icc (0 : ℝ) T) z ?_
    intro m
    change DiscreteInterpolation.path (time m) (S m) (N m) T = z
    rw [← hfinish m, DiscreteInterpolation.path_node (time m) (S m) (N m) (htime m) le_rfl, hz m]

/-- Rellich compactness is needed only for the node values: compactness of
all affine path values is derived from the compact segment hull. -/
theorem exists_path_subsequence_of_compact_nodes
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → E) (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j + 1) - A m j = ∫ u in time m j..time m (j + 1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j + 1) - S m j‖ ≤ C * ‖A m (j + 1) - A m j‖)
    {K : Set E} (hK : IsCompact K) (hnode : ∀ m j, j ≤ N m → S m j ∈ K)
    (S₀ : E) (hinitial : ∀ m, S m 0 = S₀) :
    ∃ f : C(Icc (0 : ℝ) T, E), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ z : E, (∀ m, S m (N m) = z) → f ⟨T, hT.le, le_rfl⟩ = z) ∧
      ∀ t, f t ∈ segmentHull K := by
  apply exists_path_subsequence_of_physical_energy hT hC time S A N htime hstart hfinish
    F hF hinc hstability (isCompact_segmentHull hK) _ S₀ hinitial
  intro m t ht
  have hN : 0 < N m := by
    by_contra h
    have hn : N m = 0 := by omega
    have he : T = 0 := by rw [← hfinish m, hn, hstart m]
    exact hT.ne' he
  apply path_mem_segmentHull (time m) (S m) (htime m) hN (hnode m)
  simpa only [hstart m, hfinish m] using ht

end Paths

end
end YangMillsUniqueness.DiscreteGaugeCompactness
