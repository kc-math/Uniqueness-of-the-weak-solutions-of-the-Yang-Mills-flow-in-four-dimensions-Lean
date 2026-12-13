import YangMillsUniqueness.Spatial.ScaledCoefficientEnvelope

/-! Automatic smallness of the actual W2,3 operator defect after
unit-ball rescaling of smooth coefficients equal to identity at the
center. Boundary normal adaptation remains an explicit geometric input. -/

namespace YangMillsUniqueness.Spatial.RescaledNeumannSmallness
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeightedThirdNeumannSource ScaledCoefficientEnvelope
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : IsFiniteMeasure (domainMeasure (ball (0 : Domain) 1)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem unitPositive : (0 : ℝ) < 1 := by norm_num

theorem norm_multiply_le_of_bound (f : Domain → ℝ) (hf : Continuous f) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ x ∈ closedBall (0 : Domain) 1, |f x| ≤ K) :
    ‖multiply (rank := rank) (r := 1) f hf‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro q
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae f hf q,ae_restrict_mem measurableSet_ball] with x he hx
  rw [he,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x (ball_subset_closedBall hx)) (norm_nonneg _)

variable (B : Fin 4 → Fin 4 → Domain → ℝ) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))

theorem coefficientSize_le (r : ℝ) :
    WeightedThirdNeumannBounds.coefficientSize (rank := rank) (r := 1)
      (WeightedThirdNeumannBounds.offset (rescaled B r))
      (WeightedThirdNeumannBounds.offset_smooth (rescaled B r) (rescaled_smooth B hB r)) ≤ size B hB r := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply add_le_add
  · apply norm_multiply_le_of_bound _ _ _ (norm_nonneg (value B hB r i j))
    intro x hx
    exact value_bound B hB r hx i j
  · apply norm_multiply_le_of_bound _ _ _ (norm_nonneg (derivative B hB r i j))
    intro x hx
    rw [WeightedThirdNeumannBounds.offset_derivative (rescaled B r) (rescaled_smooth B hB r),
      rescaled_derivative B hB]
    exact derivative_bound B hB r hx i j

def inverseNorm (rank : ℕ) : ℝ := ‖ThirdNeumannInverseThree.inverse (rank := rank) unitPositive‖

theorem inverseNorm_nonneg (rank : ℕ) : 0 ≤ inverseNorm rank :=
  norm_nonneg (ThirdNeumannInverseThree.inverse (rank := rank) unitPositive)

theorem inverse_size_le (r : ℝ) (w : Domain → ℝ) (hw : Continuous w)
    (hn : WeightedThirdNeumannBoundary.NormalAdapted (r := 1) (rescaled B r) w) :
    WeightedThirdNeumannInverse.size (rank := rank) unitPositive (rescaled B r) (rescaled_smooth B hB r) w hw hn ≤
      size B hB r*inverseNorm rank := by
  exact (WeightedThirdNeumannBounds.inverse_size_le (rescaled B r) (rescaled_smooth B hB r) unitPositive w hw hn).trans
    (mul_le_mul_of_nonneg_right (coefficientSize_le B hB r) (inverseNorm_nonneg rank))

theorem normalAdapted_rescaled (r : ℝ) (w : Domain → ℝ)
    (hn : WeightedThirdNeumannBoundary.NormalAdapted (r := r) B w) :
    WeightedThirdNeumannBoundary.NormalAdapted (r := 1) (rescaled B r) (fun x => w (r • x)) := by
  intro θ j
  simpa only [rescaled,one_smul] using hn θ j

theorem exists_radius (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      size B hB r < ε ∧ size B hB r*inverseNorm rank < ε := by
  have ht : Tendsto (fun r => size B hB r*inverseNorm rank) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_zero B hB h0).mul_const (inverseNorm rank)
  have he : ∀ᶠ r in 𝓝 0, size B hB r < ε ∧ size B hB r*inverseNorm rank < ε :=
    (eventually_lt B hB h0 hε).and (ht.eventually (gt_mem_nhds hε))
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨R,hR,fun r hpos hsmall => hr ?_⟩
  simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hpos] using hsmall

end
end YangMillsUniqueness.Spatial.RescaledNeumannSmallness
