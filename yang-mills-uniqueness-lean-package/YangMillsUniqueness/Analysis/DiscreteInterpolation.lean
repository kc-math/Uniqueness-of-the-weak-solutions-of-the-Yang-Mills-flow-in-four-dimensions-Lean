import YangMillsUniqueness.Analysis.DiscreteGaugeEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The actual global affine interpolation of finitely many nodes

A compactly supported step velocity is constructed from the prescribed
nodes and a strictly increasing time partition. Its Bochner primitive is
the global interpolation. Continuity, interpolation at the nodes, and
agreement with each affine segment are consequences of this construction.
The path is constant outside the partition interval and lies in the ambient
normed vector space; no group-valuedness of affine segments is asserted.
-/

namespace YangMillsUniqueness.DiscreteInterpolation
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual constant velocity on the j-th partition interval. -/
def nodeVelocity (time : ℕ → ℝ) (S : ℕ → E) (j : ℕ) : E :=
  (time (j + 1) - time j)⁻¹ • (S (j + 1) - S j)

/-- The finite step velocity, extended by zero beyond the partition. -/
def stepVelocity (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (t : ℝ) : E :=
  ∑ j ∈ Finset.range n,
    (Ioc (time j) (time (j + 1))).indicator (fun _ => nodeVelocity time S j) t

/-- The global interpolation is a genuine Bochner primitive. -/
def path (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (t : ℝ) : E :=
  S 0 + ∫ u in time 0..t, stepVelocity time S n u

/-- The step velocity belongs to L2 globally, not only on each piece. -/
theorem stepVelocity_memLp (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) :
    MemLp (stepVelocity time S n) 2 volume := by
  apply memLp_finsetSum
  intro j _
  exact memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr measure_Ioc_lt_top.ne)

/-- The compact support also gives actual global Bochner integrability. -/
theorem stepVelocity_integrable (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) :
    Integrable (stepVelocity time S n) volume := by
  apply integrable_finsetSum
  intro j _
  exact (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

/-- Strict ordering makes the indicator intervals disjoint, so the global
velocity equals exactly the specified velocity on every interval. -/
theorem stepVelocity_on_segment (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ)
    (htime : StrictMono time) {j : ℕ} (hj : j < n) {t : ℝ}
    (ht : t ∈ Ioc (time j) (time (j + 1))) :
    stepVelocity time S n t = nodeVelocity time S j := by
  unfold stepVelocity
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem ht _
  · intro k hk hkj
    apply indicator_of_notMem
    intro hkt
    rcases lt_or_gt_of_ne hkj with hkj | hjk
    · have hk1 : k + 1 ≤ j := by omega
      have hle := htime.monotone hk1
      linarith [hkt.2, ht.1]
    · have hj1 : j + 1 ≤ k := by omega
      have hle := htime.monotone hj1
      linarith [ht.2, hkt.1]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hj))

/-- The velocity vanishes outside the closed time block (with the initial
endpoint assigned zero). -/
theorem stepVelocity_eq_zero_outside (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ)
    (htime : StrictMono time) {t : ℝ} (ht : t ∉ Ioc (time 0) (time n)) :
    stepVelocity time S n t = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply indicator_of_notMem
  intro hjt
  apply ht
  exact ⟨(htime.monotone (Nat.zero_le j)).trans_lt hjt.1,
    hjt.2.trans (htime.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))⟩

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- The primitive is globally continuous, including every junction. -/
theorem continuous_path (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) :
    Continuous (path time S n) :=
  continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => (stepVelocity_integrable time S n).intervalIntegrable (a := a) (b := b)) (time 0))

/-- Exact primitive on a portion of one partition interval. -/
theorem integral_stepVelocity_on_segment (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ)
    (htime : StrictMono time) {j : ℕ} (hj : j < n) {t : ℝ}
    (ht : t ∈ Icc (time j) (time (j + 1))) :
    (∫ u in time j..t, stepVelocity time S n u) = (t - time j) • nodeVelocity time S j := by
  rw [intervalIntegral.integral_of_le ht.1]
  have heq : (∫ u in Ioc (time j) t, stepVelocity time S n u) =
      ∫ _u in Ioc (time j) t, nodeVelocity time S j := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact stepVelocity_on_segment time S n htime hj ⟨hu.1, hu.2.trans ht.2⟩
  rw [heq, integral_const]
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr ht.1)]

/-- Every prescribed node is attained by the single global path. -/
theorem path_node (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (htime : StrictMono time)
    {k : ℕ} (hk : k ≤ n) : path time S n (time k) = S k := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    have hkn : k < n := by omega
    have hkprev : k ≤ n := by omega
    have hlen : time (k + 1) - time k ≠ 0 := sub_ne_zero.mpr (htime (Nat.lt_succ_self k)).ne'
    have hi := intervalIntegral.integral_add_adjacent_intervals
      ((stepVelocity_integrable time S n).intervalIntegrable (a := time 0) (b := time k))
      ((stepVelocity_integrable time S n).intervalIntegrable (a := time k) (b := time (k + 1)))
    unfold path at ih ⊢
    rw [← hi, integral_stepVelocity_on_segment time S n htime hkn
      ⟨(htime (Nat.lt_succ_self k)).le, le_rfl⟩, ← add_assoc, ih hkprev]
    simp only [nodeVelocity, smul_smul, mul_inv_cancel₀ hlen, one_smul]
    abel

/-- The constructed global path is exactly the affine segment on each
closed partition interval, including both endpoints. -/
theorem path_eq_segment (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (htime : StrictMono time)
    {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ Icc (time j) (time (j + 1))) :
    path time S n t = DiscreteGaugeEnergy.segment (time j) (time (j + 1)) (S j) (S (j + 1)) t := by
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((stepVelocity_integrable time S n).intervalIntegrable (a := time 0) (b := time j))
    ((stepVelocity_integrable time S n).intervalIntegrable (a := time j) (b := t))
  unfold path
  rw [← hi, ← add_assoc]
  change path time S n (time j) + (∫ u in time j..t, stepVelocity time S n u) = _
  rw [path_node time S n htime hj.le, integral_stepVelocity_on_segment time S n htime hj ht]
  simp only [nodeVelocity, DiscreteGaugeEnergy.segment, smul_smul, div_eq_mul_inv]

omit [CompleteSpace E] in
/-- The global increment is represented by the actual constructed velocity. -/
theorem path_increment (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ) (s t : ℝ) :
    path time S n t - path time S n s = ∫ u in s..t, stepVelocity time S n u := by
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((stepVelocity_integrable time S n).intervalIntegrable (a := time 0) (b := s))
    ((stepVelocity_integrable time S n).intervalIntegrable (a := s) (b := t))
  unfold path
  rw [← hi]
  abel


/-- On the interior of each piece, the velocity is also the actual classical
derivative of the globally constructed path. -/
theorem hasDerivAt_path_on_segment (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ)
    (htime : StrictMono time) {j : ℕ} (hj : j < n) {t : ℝ}
    (ht : t ∈ Ioo (time j) (time (j + 1))) :
    HasDerivAt (path time S n) (nodeVelocity time S j) t := by
  apply (DiscreteGaugeEnergy.hasDerivAt_segment (time j) (time (j + 1)) (S j) (S (j + 1)) t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact path_eq_segment time S n htime hj ⟨hu.1.le, hu.2.le⟩

omit [CompleteSpace E] in
/-- Exact energy on each piece of the globally defined velocity. -/
theorem stepVelocity_segment_energy (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ)
    (htime : StrictMono time) {j : ℕ} (hj : j < n) :
    (∫ t in time j..time (j + 1), ‖stepVelocity time S n t‖ ^ 2) =
      ‖S (j + 1) - S j‖ ^ 2 / (time (j + 1) - time j) := by
  have heq : (∫ t in time j..time (j + 1), ‖stepVelocity time S n t‖ ^ 2) =
      ∫ _t in time j..time (j + 1), ‖nodeVelocity time S j‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (htime (Nat.lt_succ_self j)).le,
      intervalIntegral.integral_of_le (htime (Nat.lt_succ_self j)).le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [stepVelocity_on_segment time S n htime hj ht]
  rw [heq]
  exact DiscreteGaugeEnergy.segment_energy (htime (Nat.lt_succ_self j)) (S j) (S (j + 1))

omit [CompleteSpace E] in
/-- Exact global energy of the constructed step velocity: there is no
assumed interpolation-energy identity. -/
theorem stepVelocity_energy (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ)
    (htime : StrictMono time) :
    (∫ t, ‖stepVelocity time S n t‖ ^ 2) =
      ∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ ^ 2 / (time (j + 1) - time j) := by
  have hs : Integrable (fun t => ‖stepVelocity time S n t‖ ^ 2) volume :=
    (stepVelocity_memLp time S n).norm.integrable_sq
  calc
    (∫ t, ‖stepVelocity time S n t‖ ^ 2) =
        ∫ t in Ioc (time 0) (time n), ‖stepVelocity time S n t‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [stepVelocity_eq_zero_outside time S n htime ht, norm_zero, zero_pow (by norm_num)]
    _ = ∫ t in time 0..time n, ‖stepVelocity time S n t‖ ^ 2 :=
      (intervalIntegral.integral_of_le (htime.monotone (Nat.zero_le n))).symm
    _ = ∑ j ∈ Finset.range n, ∫ t in time j..time (j + 1), ‖stepVelocity time S n t‖ ^ 2 :=
      (intervalIntegral.sum_integral_adjacent_intervals (fun j _ =>
        hs.intervalIntegrable (a := time j) (b := time (j + 1)))).symm
    _ = _ := Finset.sum_congr rfl (fun j hj => stepVelocity_segment_energy time S n htime (Finset.mem_range.mp hj))

omit [CompleteSpace E] in
/-- The continuous interpolation has a uniform one-half Holder estimate
at arbitrary times, with its exact finite discrete energy. -/
theorem path_increment_sq_le_energy (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ)
    (htime : StrictMono time) {s t : ℝ} (hst : s ≤ t) :
    ‖path time S n t - path time S n s‖ ^ 2 ≤
      (t - s) * (∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ ^ 2 / (time (j + 1) - time j)) := by
  have hlp : MemLp (stepVelocity time S n) 2 (volume.restrict (Icc s t)) :=
    (stepVelocity_memLp time S n).mono_measure Measure.restrict_le_self
  have hb := DiscreteGaugeEnergy.increment_sq_le hst hlp (path_increment time S n s t)
  have hs : Integrable (fun u => ‖stepVelocity time S n u‖ ^ 2) volume :=
    (stepVelocity_memLp time S n).norm.integrable_sq
  have hi : (∫ u in s..t, ‖stepVelocity time S n u‖ ^ 2) ≤ ∫ u, ‖stepVelocity time S n u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hst]
    exact setIntegral_le_integral hs (ae_of_all volume fun u => sq_nonneg _) 
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hst))
  rwa [stepVelocity_energy time S n htime] at hb'


omit [CompleteSpace E] in
/-- Symmetric form of the global one-half Holder estimate, suitable for
uniform continuity and compactness arguments. -/
theorem path_increment_sq_le_abs_energy (time : ℕ → ℝ) (S : ℕ → E) (n : ℕ)
    (htime : StrictMono time) (s t : ℝ) :
    ‖path time S n t - path time S n s‖ ^ 2 ≤
      |t - s| * (∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ ^ 2 / (time (j + 1) - time j)) := by
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
      path_increment_sq_le_energy time S n htime hst
  · have h := path_increment_sq_le_energy time S n htime hts
    rw [norm_sub_rev (path time S n s) (path time S n t)] at h
    simpa only [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using h

omit [CompleteSpace E] in
/-- The constructed continuous path inherits a partition-independent
Holder bound from the physical velocity and static node stability. -/
theorem path_increment_sq_le_physical_energy
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → V} {time : ℕ → ℝ} {A : ℕ → V} {S : ℕ → E} {n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (htime : StrictMono time)
    (hF : ∀ j < n, MemLp F 2 (volume.restrict (Icc (time j) (time (j + 1)))))
    (hinc : ∀ j < n, A (j + 1) - A j = ∫ u in time j..time (j + 1), F u)
    (hstability : ∀ j < n, ‖S (j + 1) - S j‖ ≤ C * ‖A (j + 1) - A j‖)
    (s t : ℝ) :
    ‖path time S n t - path time S n s‖ ^ 2 ≤
      C ^ 2 * |t - s| * ∫ u in time 0..time n, ‖F u‖ ^ 2 := by
  have he := DiscreteGaugeEnergy.sum_segment_energy_le hC
    (fun j _ => htime (Nat.lt_succ_self j)) hF hinc hstability
  have hsum : (∑ j ∈ Finset.range n,
      ∫ _u in time j..time (j + 1), ‖nodeVelocity time S j‖ ^ 2) =
      ∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ ^ 2 / (time (j + 1) - time j) := by
    apply Finset.sum_congr rfl
    intro j _
    exact DiscreteGaugeEnergy.segment_energy (htime (Nat.lt_succ_self j)) (S j) (S (j + 1))
  change (∑ j ∈ Finset.range n,
    ∫ _u in time j..time (j + 1), ‖nodeVelocity time S j‖ ^ 2) ≤ _ at he
  rw [hsum] at he
  have h := (path_increment_sq_le_abs_energy time S n htime s t).trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg (t - s)))
  simpa only [mul_left_comm, mul_assoc] using h

end
end YangMillsUniqueness.DiscreteInterpolation
