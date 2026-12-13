import YangMillsUniqueness.Analysis.DiscreteGroupLimit

/-!
# Actual sampled gauge nodes converge to the temporal limit

A fixed choice of a partition cell retains both its time location and
the actual node. Its time error is bounded by the mesh and its squared
gauge error by mesh times the discrete energy. Thus the same sampled
nodes converge strongly to the given uniform affine limit, and their
sampling times converge to the prescribed time, including endpoints.
-/

namespace YangMillsUniqueness.DiscreteGaugeSampling

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

theorem partition_pos {T : ℝ} (hT : 0 < T) (time : ℕ → ℝ) (N : ℕ)
    (hstart : time 0 = 0) (hfinish : time N = T) : 0 < N := by
  by_contra h
  have hn : N = 0 := by omega
  have he : T = 0 := by rw [← hfinish, hn, hstart]
  exact hT.ne' he

variable {T : ℝ} (hT : 0 < T) (time : ℕ → ℝ) (N : ℕ)
    (hstart : time 0 = 0) (hfinish : time N = T)

def cellIndex (t : Icc (0 : ℝ) T) : ℕ :=
  (DiscreteGaugeCompactness.exists_partition_cell time (partition_pos hT time N hstart hfinish)
    (t := (t : ℝ)) (by simpa only [hstart, hfinish] using t.property)).choose

theorem cellIndex_spec (t : Icc (0 : ℝ) T) :
    cellIndex hT time N hstart hfinish t < N ∧
      (t : ℝ) ∈ Icc (time (cellIndex hT time N hstart hfinish t))
        (time (cellIndex hT time N hstart hfinish t+1)) :=
  (DiscreteGaugeCompactness.exists_partition_cell time (partition_pos hT time N hstart hfinish)
    (t := (t : ℝ)) (by simpa only [hstart, hfinish] using t.property)).choose_spec

theorem sampling_time_error {mesh : ℝ} (hmesh : ∀ j < N, time (j+1)-time j ≤ mesh)
    (t : Icc (0 : ℝ) T) : dist (time (cellIndex hT time N hstart hfinish t)) (t : ℝ) ≤ mesh := by
  obtain ⟨hj, hc⟩ := cellIndex_spec hT time N hstart hfinish t
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [hmesh _ hj, hc.1, hc.2], by linarith [hmesh _ hj, hc.1, hc.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem sampling_value_error (S : ℕ → E) (htime : StrictMono time)
    {mesh : ℝ} (hmesh : ∀ j < N, time (j+1)-time j ≤ mesh) (t : Icc (0 : ℝ) T) :
    ‖S (cellIndex hT time N hstart hfinish t)-DiscreteInterpolation.path time S N t‖^2 ≤
      mesh*(∑ j ∈ Finset.range N, ‖S (j+1)-S j‖^2/(time (j+1)-time j)) := by
  obtain ⟨hj, hc⟩ := cellIndex_spec hT time N hstart hfinish t
  have he : 0 ≤ ∑ j ∈ Finset.range N, ‖S (j+1)-S j‖^2/(time (j+1)-time j) := by
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (htime (Nat.lt_succ_self j))).le
  have hb := DiscreteInterpolation.path_increment_sq_le_energy time S N htime hc.1
  rw [DiscreteInterpolation.path_node time S N htime hj.le] at hb
  have hlen : (t : ℝ)-time (cellIndex hT time N hstart hfinish t) ≤ mesh := by
    linarith [hmesh _ hj, hc.2]
  rw [norm_sub_rev]
  exact hb.trans (mul_le_mul_of_nonneg_right hlen he)

omit time N hstart hfinish in
theorem sampled_nodes_converge
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → E) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m)) (hstart : ∀ m, time m 0 = 0)
    (hfinish : ∀ m, time m (N m) = T)
    (mesh : ℕ → ℝ) (hmesh : ∀ m j, j < N m → time m (j+1)-time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0)) {M : ℝ}
    (henergy : ∀ m, (∑ j ∈ Finset.range (N m), ‖S m (j+1)-S m j‖^2/(time m (j+1)-time m j)) ≤ M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : Icc (0 : ℝ) T → E}
    (hlim : TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
      DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop)
    (t : Icc (0 : ℝ) T) :
    Tendsto (fun m => time (φ m) (cellIndex hT (time (φ m)) (N (φ m)) (hstart (φ m)) (hfinish (φ m)) t))
      atTop (𝓝 (t : ℝ)) ∧
    Tendsto (fun m => S (φ m) (cellIndex hT (time (φ m)) (N (φ m)) (hstart (φ m)) (hfinish (φ m)) t))
      atTop (𝓝 (f t)) := by
  have hmesh0 (m : ℕ) : 0 ≤ mesh m :=
    (sub_pos.mpr (htime m (Nat.lt_succ_self 0))).le.trans
      (hmesh m 0 (partition_pos hT (time m) (N m) (hstart m) (hfinish m)))
  have hm := hmeshlim.comp hφ.tendsto_atTop
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun m =>
      sampling_time_error hT (time (φ m)) (N (φ m)) (hstart (φ m)) (hfinish (φ m)) (hmesh (φ m)) t) hm
  · have he (m : ℕ) :
        ‖S (φ m) (cellIndex hT (time (φ m)) (N (φ m)) (hstart (φ m)) (hfinish (φ m)) t)-
          DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t‖ ≤ Real.sqrt (mesh (φ m)*M) := by
      apply Real.le_sqrt_of_sq_le
      exact (sampling_value_error hT (time (φ m)) (N (φ m)) (hstart (φ m)) (hfinish (φ m))
        (S (φ m)) (htime (φ m)) (hmesh (φ m)) t).trans
          (mul_le_mul_of_nonneg_left (henergy (φ m)) (hmesh0 (φ m)))
    have he0 := squeeze_zero (fun _ => norm_nonneg _) he
      (show Tendsto (fun m => Real.sqrt (mesh (φ m)*M)) atTop (𝓝 0) by
        simpa only [Function.comp_def,zero_mul, Real.sqrt_zero] using (hm.mul_const M).sqrt)
    have hd := tendsto_zero_iff_norm_tendsto_zero.mpr he0
    simpa only [sub_add_cancel, zero_add] using hd.add (hlim.tendsto_at t)

end
end YangMillsUniqueness.DiscreteGaugeSampling
