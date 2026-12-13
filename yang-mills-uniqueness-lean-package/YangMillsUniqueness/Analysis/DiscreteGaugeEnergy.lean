import YangMillsUniqueness.Analysis.ForcedSkewEstimate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Time estimates for discrete gauge selection

The input is a curve represented by its Bochner integral and node gauges whose
increments satisfy a static stability estimate. The time-energy bounds below
are derived from those inputs, rather than assumed. In particular, the energy
of the actual affine segments is uniformly bounded by the physical velocity's
L2 energy, independently of the partition. These are estimates for discrete
approximations; extraction of a group-valued Sobolev limit is a separate step.
-/

open Set MeasureTheory
open scoped BigOperators

namespace YangMillsUniqueness.DiscreteGaugeEnergy

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Affine interpolation of two gauge nodes in the ambient matrix space. -/
def segment (a b : ℝ) (x y : E) (t : ℝ) : E :=
  x + ((t - a) / (b - a)) • (y - x)

theorem segment_left (a b : ℝ) (x y : E) : segment a b x y a = x := by
  simp [segment]

theorem segment_right {a b : ℝ} (hab : a ≠ b) (x y : E) :
    segment a b x y b = y := by
  simp [segment, sub_ne_zero.mpr hab.symm]

/-- The velocity of a segment is its actual derivative. -/
theorem hasDerivAt_segment (a b : ℝ) (x y : E) (t : ℝ) :
    HasDerivAt (segment a b x y) ((b - a)⁻¹ • (y - x)) t := by
  unfold segment
  simpa only [one_div, id_eq] using
    ((((hasDerivAt_id t).sub_const a).div_const (b - a)).smul_const (y - x)).const_add x

/-- Exact time energy of one affine segment, with its true interval length. -/
theorem segment_energy {a b : ℝ} (hab : a < b) (x y : E) :
    (∫ _t in a..b, ‖(b - a)⁻¹ • (y - x)‖ ^ 2) = ‖y - x‖ ^ 2 / (b - a) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  simp only [intervalIntegral.integral_const, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  field_simp

/-- Genuine L2 time Cauchy--Schwarz for a curve increment given by an integral. -/
theorem increment_sq_le {F : ℝ → V} {a b : ℝ} {x y : V}
    (hab : a ≤ b) (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hinc : y - x = ∫ t in a..b, F t) :
    ‖y - x‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖F t‖ ^ 2 := by
  have hI : 0 ≤ ∫ t in a..b, ‖F t‖ :=
    intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
  have hn : ‖y - x‖ ≤ ∫ t in a..b, ‖F t‖ := by
    rw [hinc]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  exact ((sq_le_sq₀ (norm_nonneg _) hI).mpr hn).trans
    (integral_norm_sq_le_length_mul_integral_sq hab hF)

omit [NormedSpace ℝ E] in
/-- Static stability controls the energy of the next gauge increment. -/
theorem gauge_increment_energy_le {F : ℝ → V} {a b C : ℝ}
    {x y : V} {S T : E} (hab : a < b) (hC : 0 ≤ C)
    (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hinc : y - x = ∫ t in a..b, F t)
    (hstability : ‖T - S‖ ≤ C * ‖y - x‖) :
    ‖T - S‖ ^ 2 / (b - a) ≤ C ^ 2 * ∫ t in a..b, ‖F t‖ ^ 2 := by
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hstability
  rw [mul_pow] at hs
  have hi := mul_le_mul_of_nonneg_left (increment_sq_le hab.le hF hinc) (sq_nonneg C)
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  nlinarith [hs.trans hi]

/-- The total velocity energy of all affine pieces is partition independent. -/
theorem sum_segment_energy_le {F : ℝ → V} {time : ℕ → ℝ}
    {A : ℕ → V} {S : ℕ → E} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (htime : ∀ j < n, time j < time (j + 1))
    (hF : ∀ j < n, MemLp F 2 (volume.restrict (Icc (time j) (time (j + 1)))))
    (hinc : ∀ j < n, A (j + 1) - A j = ∫ t in time j..time (j + 1), F t)
    (hstability : ∀ j < n, ‖S (j + 1) - S j‖ ≤ C * ‖A (j + 1) - A j‖) :
    (∑ j ∈ Finset.range n,
      ∫ _t in time j..time (j + 1),
        ‖(time (j + 1) - time j)⁻¹ • (S (j + 1) - S j)‖ ^ 2) ≤
      C ^ 2 * ∫ t in time 0..time n, ‖F t‖ ^ 2 := by
  have hint : ∀ j < n,
      IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume (time j) (time (j + 1)) := by
    intro j hj
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (htime j hj).le]
    exact (hF j hj).norm.integrable_sq
  calc
    _ ≤ ∑ j ∈ Finset.range n, C ^ 2 * ∫ t in time j..time (j + 1), ‖F t‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      rw [segment_energy (htime j hjn)]
      exact gauge_increment_energy_le (htime j hjn) hC (hF j hjn)
        (hinc j hjn) (hstability j hjn)
    _ = _ := by
      rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals hint]

/-- Ambient affine interpolation differs from its left step value by at most
the size of the node jump. It is not claimed to be group valued. -/
theorem segment_sub_left_le {a b t : ℝ} {x y : E} (hab : a < b)
    (ht : t ∈ Icc a b) : ‖segment a b x y t - x‖ ≤ ‖y - x‖ := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hnonneg : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
  have hle : (t - a) / (b - a) ≤ 1 := (div_le_one hpos).mpr (by linarith [ht.2])
  simp only [segment, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

/-- The affine/step discrepancy is O(sqrt(mesh)) in squared norm. -/
theorem segment_step_error_sq_le {F : ℝ → V} {a b t C mesh : ℝ}
    {x y : V} {S T : E} (hab : a < b) (hC : 0 ≤ C) (ht : t ∈ Icc a b)
    (hmesh : b - a ≤ mesh) (hF : MemLp F 2 (volume.restrict (Icc a b)))
    (hinc : y - x = ∫ u in a..b, F u)
    (hstability : ‖T - S‖ ≤ C * ‖y - x‖) :
    ‖segment a b S T t - S‖ ^ 2 ≤ C ^ 2 * mesh * ∫ u in a..b, ‖F u‖ ^ 2 := by
  have he := gauge_increment_energy_le hab hC hF hinc hstability
  have hj := (div_le_iff₀ (sub_pos.mpr hab)).mp he
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg (T - S))).mpr
    (segment_sub_left_le (x := S) (y := T) hab ht)
  have hI : 0 ≤ ∫ u in a..b, ‖F u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hmesh (mul_nonneg (sq_nonneg C) hI)
  nlinarith [hs.trans hj]

omit [NormedSpace ℝ E] in
/-- Telescoping controls displacement by all intervening node jumps. -/
theorem norm_node_displacement_le_sum (S : ℕ → E) (n : ℕ) :
    ‖S n - S 0‖ ≤ ∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      ‖S (n + 1) - S 0‖ = ‖(S n - S 0) + (S (n + 1) - S n)‖ := by
        congr 1
        abel
      _ ≤ ‖S n - S 0‖ + ‖S (n + 1) - S n‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ih le_rfl

omit [NormedSpace ℝ E] in
/-- A whole block of node jumps is controlled by the actual time integral. -/
theorem node_displacement_le_integral {F : ℝ → V} {time : ℕ → ℝ}
    {A : ℕ → V} {S : ℕ → E} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (htime : ∀ j < n, time j ≤ time (j + 1))
    (hF : ∀ j < n, MemLp F 2 (volume.restrict (Icc (time j) (time (j + 1)))))
    (hinc : ∀ j < n, A (j + 1) - A j = ∫ t in time j..time (j + 1), F t)
    (hstability : ∀ j < n, ‖S (j + 1) - S j‖ ≤ C * ‖A (j + 1) - A j‖) :
    ‖S n - S 0‖ ≤ C * ∫ t in time 0..time n, ‖F t‖ := by
  have hint : ∀ j < n,
      IntervalIntegrable (fun t => ‖F t‖) volume (time j) (time (j + 1)) := by
    intro j hj
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (htime j hj)]
    exact (hF j hj).norm.integrable (by norm_num)
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ := norm_node_displacement_le_sum S n
    _ ≤ ∑ j ∈ Finset.range n, C * ∫ t in time j..time (j + 1), ‖F t‖ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      apply (hstability j hjn).trans
      apply mul_le_mul_of_nonneg_left _ hC
      rw [hinc j hjn]
      exact intervalIntegral.norm_integral_le_integral_norm (htime j hjn)
    _ = _ := by
      rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals hint]

omit [NormedSpace ℝ E] in
/-- The discrete gauges have a uniform one-half Holder bound at the nodes.
Applying this to a shifted node sequence gives the bound between any two nodes. -/
theorem node_displacement_sq_le {F : ℝ → V} {time : ℕ → ℝ}
    {A : ℕ → V} {S : ℕ → E} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (htime : Monotone time)
    (hF : MemLp F 2 (volume.restrict (Icc (time 0) (time n))))
    (hinc : ∀ j < n, A (j + 1) - A j = ∫ t in time j..time (j + 1), F t)
    (hstability : ∀ j < n, ‖S (j + 1) - S j‖ ≤ C * ‖A (j + 1) - A j‖) :
    ‖S n - S 0‖ ^ 2 ≤ C ^ 2 * (time n - time 0) * ∫ t in time 0..time n, ‖F t‖ ^ 2 := by
  have hlocal : ∀ j < n,
      MemLp F 2 (volume.restrict (Icc (time j) (time (j + 1)))) := by
    intro j hj
    exact hF.mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc (htime (Nat.zero_le j)) (htime (Nat.succ_le_of_lt hj))))
  have hb := node_displacement_le_integral hC
    (fun j _ => htime (Nat.le_succ j)) hlocal hinc hstability
  have hI : 0 ≤ ∫ t in time 0..time n, ‖F t‖ :=
    intervalIntegral.integral_nonneg (htime (Nat.zero_le n)) (fun _ _ => norm_nonneg _)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hI)).mpr hb
  rw [mul_pow] at hs
  have hcs := mul_le_mul_of_nonneg_left
    (integral_norm_sq_le_length_mul_integral_sq (htime (Nat.zero_le n)) hF) (sq_nonneg C)
  exact hs.trans (by simpa only [mul_assoc] using hcs)

end

end YangMillsUniqueness.DiscreteGaugeEnergy
