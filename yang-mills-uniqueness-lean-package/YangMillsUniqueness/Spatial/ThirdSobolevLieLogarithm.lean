import YangMillsUniqueness.Spatial.ThirdSobolevLogarithm
import YangMillsUniqueness.Spatial.ThirdSobolevExponentialPointwise
import YangMillsUniqueness.Spatial.ThirdSobolevBounded
import YangMillsUniqueness.Geometry.ClosedGroupSmallLog

/-!
# Actual group-valued W2,3 fields have a small Lie-valued logarithm

The ambient analytic W2,3 logarithm tends to zero at the identity. Its
proved Linfinity realization therefore lies pointwise in the finite
matrix exponential's small branch. The actual exponential identity and
the closed group's constructed Lie logarithm then imply Lie membership
of the same logarithmic potential. No Lie-valued logarithm premise or
elliptic inverse is used.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevLieLogarithm
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdSobolevAlgebra
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

theorem norm_ae_le_norm_top {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] (μ : Measure Ω) (f : Lp V ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have htop : eLpNormEssSup f μ ≠ ∞ := by
    simpa only [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] using Lp.eLpNorm_ne_top f
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  simpa only [toReal_enorm,Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] using ENNReal.toReal_mono htop hx

theorem eventually_logarithm_mem_lie (G : ClosedMatrixGroup rank) :
    ∀ᶠ S : ThirdSobolevAlgebra.Space rank c r in 𝓝 (unit c),
      S ∈ (ThirdSobolevLogarithm.chart c hr).target ∧
      ((∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) S x ∈ G.carrier) →
        ∀ᵐ x ∂domainMeasure (ball c r),
          value (ball c r) (ThirdSobolevLogarithm.logarithm c hr S) x ∈ G.lie) := by
  obtain ⟨δ,hδ,hsmall⟩ := G.exists_exp_mem_lie_radius
  have hlog : Tendsto (ThirdSobolevLogarithm.logarithm (rank := rank) c hr)
      (𝓝 (unit c)) (𝓝 0) := by
    simpa only [ThirdSobolevLogarithm.logarithm_unit] using
      (ThirdSobolevLogarithm.logarithm_strict_unit (rank := rank) c hr).continuousAt.tendsto
  have hnorm : Tendsto (fun S : ThirdSobolevAlgebra.Space rank c r =>
      ‖ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevLogarithm.logarithm c hr S)‖)
      (𝓝 (unit c)) (𝓝 0) := by
    have hlim := ((ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).continuous.tendsto 0).comp hlog
    simpa only [map_zero,norm_zero,Function.comp_def] using hlim.norm
  have hbound : ∀ᶠ S : ThirdSobolevAlgebra.Space rank c r in 𝓝 (unit c),
      ‖ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevLogarithm.logarithm c hr S)‖ < δ :=
    (tendsto_order.mp hnorm).2 δ hδ
  have htarget : ∀ᶠ S : ThirdSobolevAlgebra.Space rank c r in 𝓝 (unit c),
      S ∈ (ThirdSobolevLogarithm.chart c hr).target :=
    (ThirdSobolevLogarithm.chart c hr).open_target.mem_nhds (ThirdSobolevLogarithm.unit_mem_target c hr)
  filter_upwards [hbound,htarget] with S hb ht
  refine ⟨ht,?_⟩
  intro hS
  have he := ThirdSobolevExponentialPointwise.exponential_ae c hr (ThirdSobolevLogarithm.logarithm c hr S)
  rw [ThirdSobolevLogarithm.exponential_logarithm c hr ht] at he
  filter_upwards [hS,he,ThirdSobolevBounded.valueInfinityL_ae c hr (ThirdSobolevLogarithm.logarithm c hr S),
    norm_ae_le_norm_top (domainMeasure (ball c r))
      (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevLogarithm.logarithm c hr S))]
    with x hx heq hval hn
  apply hsmall (value (ball c r) (ThirdSobolevLogarithm.logarithm c hr S) x)
  · rw [← hval]
    exact hn.trans_lt hb
  · exact heq ▸ hx

theorem exists_logarithm_mem_lie_radius (G : ClosedMatrixGroup rank) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : ThirdSobolevAlgebra.Space rank c r, ‖S-unit c‖ < ε →
      S ∈ (ThirdSobolevLogarithm.chart c hr).target ∧
      ((∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) S x ∈ G.carrier) →
        ∀ᵐ x ∂domainMeasure (ball c r),
          value (ball c r) (ThirdSobolevLogarithm.logarithm c hr S) x ∈ G.lie) := by
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_logarithm_mem_lie c hr G)
  exact ⟨ε,hε,fun S hS => hnear (by simpa only [dist_eq_norm] using hS)⟩

end
end YangMillsUniqueness.Spatial.ThirdSobolevLieLogarithm
