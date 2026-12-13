import YangMillsUniqueness.Analysis.DiscreteRelativeGenerator
import YangMillsUniqueness.Analysis.DiscreteLeftStep
import YangMillsUniqueness.Analysis.ClosedGroupTimeAction
import Mathlib.Topology.Order.ProjIcc

/-!
# The discrete Sobolev value is the actual logarithmic step velocity

The group-valued left step is measurable and converges to the same
continuous gauge. Literal cell identities identify the constructed
Sobolev graph value with left-transpose multiplication of the actual
step velocity. This connects spatial graph compactness to the same weak
velocity retained by the existing temporal compactness theorem.
-/

namespace YangMillsUniqueness.DiscreteGeneratorIdentification

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment ClosedGroupLogarithmLp DiscreteRelativeGenerator
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} (G : ClosedMatrixGroup rank)

def multiplier (time : ℕ → ℝ) (P : ℕ → Node G c r) (n : ℕ) : ℝ → Value (μ := domainMeasure (ball c r)) G :=
  DiscreteLeftStep.value time (fun j => (P j).gauge) n

theorem measurable_multiplier (time : ℕ → ℝ) (P : ℕ → Node G c r) (n : ℕ) :
    StronglyMeasurable (multiplier G time P n) := DiscreteLeftStep.stronglyMeasurable time (fun j => (P j).gauge) n

theorem value_eq_action (time : ℕ → ℝ) (P : ℕ → Node G c r) (n : ℕ) (htime : StrictMono time) :
    TimeSobolevGraph.value (ball c r) volume (field G time P n) =
      ClosedGroupTimeAction.action volume G (multiplier G time P n) (measurable_multiplier G time P n)
        (DiscreteVelocityLimit.velocityLp time (fun j => (P j).gauge.val) n) := by
  apply Lp.ext
  filter_upwards [DiscreteSobolevField.value_on_cells (ball c r) time (increment G P) n htime,
    DiscreteSobolevField.value_outside (ball c r) time (increment G P) n htime,
    ClosedGroupTimeAction.action_ae volume G (multiplier G time P n) (measurable_multiplier G time P n)
      (DiscreteVelocityLimit.velocityLp time (fun j => (P j).gauge.val) n),
    DiscreteVelocityLimit.velocityLp_ae time (fun j => (P j).gauge.val) n] with t hc ho ha hv
  rw [ha, hv]
  by_cases ht : t ∈ Ioc (time 0) (time n)
  · obtain ⟨j, hj, htj⟩ := DiscreteLeftStep.exists_cell time n ht
    rw [DiscreteInterpolation.stepVelocity_on_segment time (fun j => (P j).gauge.val) n htime hj htj]
    have hQ : multiplier G time P n t = (P j).gauge :=
      DiscreteLeftStep.on_segment time (fun j => (P j).gauge) n htime hj htj
    rw [hQ, DiscreteInterpolation.nodeVelocity, ClosedGroupLogarithmCalculus.logarithm_smul]
    exact hc j hj htj
  · rw [DiscreteInterpolation.stepVelocity_eq_zero_outside time (fun j => (P j).gauge.val) n htime ht,
      ClosedGroupLogarithmCalculus.logarithm_zero]
    exact ho ht

def limitMultiplier {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Value (μ := domainMeasure (ball c r)) G))
    (S₀ : Value (μ := domainMeasure (ball c r)) G) : ℝ → Value (μ := domainMeasure (ball c r)) G :=
  fun t => if t ∈ Icc 0 T then f (projIcc 0 T hT t) else S₀

theorem measurable_limitMultiplier {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Value (μ := domainMeasure (ball c r)) G))
    (S₀ : Value (μ := domainMeasure (ball c r)) G) : StronglyMeasurable (limitMultiplier G hT f S₀) :=
  StronglyMeasurable.piecewise measurableSet_Icc
    (f.continuous.comp continuous_projIcc).stronglyMeasurable stronglyMeasurable_const

theorem multiplier_tendsto {T : ℝ} (hT : 0 < T)
    (time : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Node G c r) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m)) (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (mesh : ℕ → ℝ) (hmesh : ∀ m j, j < N m → time m (j+1)-time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0)) {M : ℝ}
    (henergy : ∀ m, (∑ j ∈ Finset.range (N m), ‖(P m (j+1)).gauge.val-(P m j).gauge.val‖^2/
      (time m (j+1)-time m j)) ≤ M)
    (f : C(Icc (0 : ℝ) T, Value (μ := domainMeasure (ball c r)) G))
    (S₀ : Value (μ := domainMeasure (ball c r)) G) (hinitial : ∀ m, (P m 0).gauge = S₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
      DiscreteInterpolation.path (time (φ m)) (fun j => (P (φ m) j).gauge.val) (N (φ m)) t)
      (fun t => (f t).val) atTop) (t : ℝ) :
    Tendsto (fun m => multiplier G (time (φ m)) (P (φ m)) (N (φ m)) t) atTop
      (𝓝 (limitMultiplier G hT.le f S₀ t)) := by
  by_cases ht : t ∈ Icc 0 T
  · have hh := DiscreteLeftStep.tendsto_same_limit hT time (fun m j => (P m j).gauge.val) N
      htime hstart hfinish mesh hmesh hmeshlim henergy hφ hlim ⟨t, ht⟩
    apply tendsto_subtype_rng.mpr
    have hmap (m : ℕ) : DiscreteLeftStep.value (time (φ m)) (fun j => (P (φ m) j).gauge.val) (N (φ m)) t =
        (multiplier G (time (φ m)) (P (φ m)) (N (φ m)) t).val :=
      DiscreteLeftStep.map (fun Q : Value (μ := domainMeasure (ball c r)) G => Q.val)
        (time (φ m)) (fun j => (P (φ m) j).gauge) (N (φ m)) t
    simpa only [hmap, limitMultiplier, ite_eq_left ht, projIcc_of_mem hT.le ht] using hh
  · have he (m : ℕ) : multiplier G (time (φ m)) (P (φ m)) (N (φ m)) t = S₀ := by
      apply (DiscreteLeftStep.outside (time (φ m)) (fun j => (P (φ m) j).gauge) (N (φ m)) (htime (φ m)) ?_).trans
        (hinitial (φ m))
      simpa only [hstart (φ m), hfinish (φ m)] using
        (fun h : t ∈ Ioc 0 T => ht ⟨h.1.le, h.2⟩)
    simpa only [he, limitMultiplier, ite_eq_right ht] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => S₀) atTop (𝓝 S₀))

end
end YangMillsUniqueness.DiscreteGeneratorIdentification
