import YangMillsUniqueness.Analysis.DiscreteGaugeSampling
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Actual measurable left-node sampling and convergence

A finite piecewise definition stays in the target at every time, so it
also defines group-valued step multipliers. It uses left node values on
half-open cells and the initial value outside the partition. The actual
interpolation energy and mesh prove convergence to the same uniform limit.
-/

namespace YangMillsUniqueness.DiscreteLeftStep

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {E : Type*}

def value (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) : ℝ → E :=
  Nat.rec (motive := fun _ => ℝ → E) (fun _ => S 0)
    (fun k previous t => if t ∈ Ioc (time k) (time (k+1)) then S k else previous t) n

@[simp] theorem value_zero (time : ℕ → ℝ) (S : ℕ → E) (t : ℝ) : value time S 0 t = S 0 := rfl

@[simp] theorem value_succ (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (t : ℝ) :
    value time S (n+1) t = if t ∈ Ioc (time n) (time (n+1)) then S n else value time S n t := rfl

theorem map {F : Type*} (f : E → F) (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (t : ℝ) :
    value time (fun j => f (S j)) n t = f (value time S n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [value_succ]
    split_ifs <;> simp only [ih]

theorem on_segment (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (htime : StrictMono time)
    {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ Ioc (time j) (time (j+1))) :
    value time S n t = S j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : j = n
    · subst j
      simp only [value_succ, ite_eq_left ht]
    · have hjn : j < n := by omega
      have hnot : t ∉ Ioc (time n) (time (n+1)) := by
        intro hn
        have hle := htime.monotone (Nat.succ_le_of_lt hjn)
        linarith [ht.2, hn.1]
      simp only [value_succ, ite_eq_right hnot]
      exact ih hjn

theorem outside (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (htime : StrictMono time)
    {t : ℝ} (ht : t ∉ Ioc (time 0) (time n)) : value time S n t = S 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnot : t ∉ Ioc (time n) (time (n+1)) := by
      intro hn
      exact ht ⟨(htime.monotone (Nat.zero_le n)).trans_lt hn.1, hn.2⟩
    have hprev : t ∉ Ioc (time 0) (time n) := by
      intro hn
      exact ht ⟨hn.1, hn.2.trans (htime.monotone (Nat.le_succ n))⟩
    simp only [value_succ, ite_eq_right hnot]
    exact ih hprev

theorem exists_cell (time : ℕ → ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (time 0) (time n)) :
    ∃ j < n, t ∈ Ioc (time j) (time (j+1)) := by
  induction n with
  | zero => exact (not_lt_of_ge ht.2 ht.1).elim
  | succ n ih =>
    by_cases hn : t ≤ time n
    · obtain ⟨j, hj, hc⟩ := ih ⟨ht.1, hn⟩
      exact ⟨j, hj.trans (Nat.lt_succ_self n), hc⟩
    · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge hn, ht.2⟩

theorem stronglyMeasurable [TopologicalSpace E] (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) :
    StronglyMeasurable (value time S n) := by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih => exact StronglyMeasurable.piecewise measurableSet_Ioc stronglyMeasurable_const ih

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem error_sq (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (htime : StrictMono time)
    {mesh : ℝ} (hm : 0 ≤ mesh) (hmesh : ∀ j < n, time (j+1)-time j ≤ mesh)
    {t : ℝ} (ht : t ∈ Icc (time 0) (time n)) :
    ‖value time S n t-DiscreteInterpolation.path time S n t‖^2 ≤
      mesh*(∑ j ∈ Finset.range n, ‖S (j+1)-S j‖^2/(time (j+1)-time j)) := by
  have he : 0 ≤ ∑ j ∈ Finset.range n, ‖S (j+1)-S j‖^2/(time (j+1)-time j) := by
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (htime (Nat.lt_succ_self j))).le
  by_cases ht₀ : t = time 0
  · subst t
    rw [outside time S n htime (fun h => lt_irrefl _ h.1),
      DiscreteInterpolation.path_node time S n htime (Nat.zero_le n), sub_self, norm_zero, zero_pow (by norm_num)]
    exact mul_nonneg hm he
  · obtain ⟨j, hj, hc⟩ := exists_cell time n ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀), ht.2⟩
    rw [on_segment time S n htime hj hc, norm_sub_rev]
    have hb := DiscreteInterpolation.path_increment_sq_le_energy time S n htime hc.1.le
    rw [DiscreteInterpolation.path_node time S n htime hj.le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith [hmesh j hj, hc.2]) he)

theorem tendsto_same_limit {T : ℝ} (hT : 0 < T)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → E) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m)) (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (mesh : ℕ → ℝ) (hmesh : ∀ m j, j < N m → time m (j+1)-time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0)) {M : ℝ}
    (henergy : ∀ m, (∑ j ∈ Finset.range (N m), ‖S m (j+1)-S m j‖^2/(time m (j+1)-time m j)) ≤ M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : Icc (0 : ℝ) T → E}
    (hlim : TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
      DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop)
    (t : Icc (0 : ℝ) T) :
    Tendsto (fun m => value (time (φ m)) (S (φ m)) (N (φ m)) t) atTop (𝓝 (f t)) := by
  have hm₀ (m : ℕ) : 0 ≤ mesh m :=
    (sub_pos.mpr (htime m (Nat.lt_succ_self 0))).le.trans
      (hmesh m 0 (DiscreteGaugeSampling.partition_pos hT (time m) (N m) (hstart m) (hfinish m)))
  have he (m : ℕ) : ‖value (time (φ m)) (S (φ m)) (N (φ m)) t-
      DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t‖ ≤ Real.sqrt (mesh (φ m)*M) := by
    apply Real.le_sqrt_of_sq_le
    apply (error_sq (time (φ m)) (S (φ m)) (N (φ m)) (htime (φ m)) (hm₀ (φ m)) (hmesh (φ m))
      (by simpa only [hstart (φ m), hfinish (φ m)] using t.property)).trans
    exact mul_le_mul_of_nonneg_left (henergy (φ m)) (hm₀ (φ m))
  have hzero := squeeze_zero (fun _ => norm_nonneg _) he
    (show Tendsto (fun m => Real.sqrt (mesh (φ m)*M)) atTop (𝓝 0) by
      simpa only [Function.comp_def, zero_mul, Real.sqrt_zero] using ((hmeshlim.comp hφ.tendsto_atTop).mul_const M).sqrt)
  have hd := tendsto_zero_iff_norm_tendsto_zero.mpr hzero
  simpa only [sub_add_cancel, zero_add] using hd.add (hlim.tendsto_at t)

end
end YangMillsUniqueness.DiscreteLeftStep
