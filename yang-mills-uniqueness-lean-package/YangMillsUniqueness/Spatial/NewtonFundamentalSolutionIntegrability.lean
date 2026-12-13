import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionApproximateIdentity

/-!
# Genuine local integrability and regularization limits of the Newton potential

Polar integration proves local integrability of the actual singular
potential. Positive regularizations are dominated by that potential away
from the null singleton, so their actual compact-test integrals converge
by dominated convergence. No fundamental-solution identity is assumed.
-/

namespace YangMillsUniqueness.Spatial.NewtonFundamentalSolutionIntegrability
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel
open NewtonFundamentalSolutionRegularization
open scoped Topology BigOperators
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 2

theorem potential_nonneg (x : Domain) : 0 ≤ potential x := by
  unfold potential squareNorm
  positivity

theorem potential_integrableOn_ball (R : ℝ) :
    IntegrableOn potential (ball (0 : Domain) R) := by
  let f : ℝ → ℝ := fun r => if r<R then (r^2)⁻¹ else 0
  have hI : Integrable ((Ioo (0 : ℝ) R).indicator (fun r : ℝ => r)) volume :=
    (((continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo)
  have hf : IntegrableOn (fun r : ℝ => r^3*f r) (Ioi 0) := by
    apply hI.restrict.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    by_cases h : r<R
    · rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) R from ⟨hr,h⟩)]
      dsimp [f]
      rw [ite_eq_left h]
      field_simp
    · rw [indicator_of_notMem (show r ∉ Ioo (0 : ℝ) R from fun hx => h hx.2)]
      simp only [f,ite_eq_right h,mul_zero]
  have hi : Integrable (fun x : Domain => f ‖x‖) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure Domain) (f := f)).2
    simpa only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul] using hf
  have he : (fun x : Domain => f ‖x‖) = (ball (0 : Domain) R).indicator potential := by
    funext x
    simp only [f,indicator,mem_ball_zero_iff,potential,squareNorm]
  rw [he] at hi
  exact (integrable_indicator_iff measurableSet_ball).mp hi

theorem potential_locallyIntegrable : LocallyIntegrable potential (volume : Measure Domain) := by
  intro x
  refine ⟨ball (0 : Domain) (‖x‖+1),isOpen_ball.mem_nhds ?_,potential_integrableOn_ball _⟩
  simp only [mem_ball_zero_iff]
  linarith

theorem regularized_le_potential (ε : ℝ) {x : Domain} (hx : x ≠ 0) : regularized ε x ≤ potential x := by
  unfold regularized denominator potential
  exact inv_anti₀ (squareNorm_pos hx) (by nlinarith [sq_nonneg ε])

theorem regularized_tendsto {ε : ℕ → ℝ} (hlim : Tendsto ε atTop (𝓝 0)) {x : Domain} (hx : x ≠ 0) :
    Tendsto (fun n => regularized (ε n) x) atTop (𝓝 (potential x)) := by
  have hq : Tendsto (fun n => (ε n)^2+squareNorm x) atTop (𝓝 (squareNorm x)) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0),zero_add] using (hlim.pow 2).add_const (squareNorm x)
  exact hq.inv₀ (squareNorm_pos hx).ne'

theorem integrable_potential_test (f : Domain → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => potential x*f x) volume := by
  simpa only [smul_eq_mul] using potential_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hs

theorem integral_regularized_test_tendsto {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (f : Domain → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun n => ∫ x : Domain, regularized (ε n) x*f x) atTop
      (𝓝 (∫ x : Domain, potential x*f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => potential x*‖f x‖)
  · intro n
    exact ((contDiff_regularized (hε n)).continuous.mul hf).aestronglyMeasurable
  · exact integrable_potential_test _ hf.norm hs.norm
  · intro n
    have hne : ∀ᵐ x : Domain ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure Domain)) (0 : Domain))
    filter_upwards [hne] with x hx
    rw [norm_mul,Real.norm_of_nonneg (regularized_nonneg (ε n) x)]
    exact mul_le_mul_of_nonneg_right (regularized_le_potential (ε n) hx) (norm_nonneg _)
  · have hne : ∀ᵐ x : Domain ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure Domain)) (0 : Domain))
    filter_upwards [hne] with x hx
    exact (regularized_tendsto hlim hx).mul_const (f x)

end
end YangMillsUniqueness.Spatial.NewtonFundamentalSolutionIntegrability
