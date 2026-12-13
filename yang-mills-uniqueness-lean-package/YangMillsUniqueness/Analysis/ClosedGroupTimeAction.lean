import YangMillsUniqueness.Analysis.ClosedGroupLogarithmCalculus
import YangMillsUniqueness.Analysis.WeakStrongPairing

/-!
# Weak temporal velocities under actual group-valued time multipliers

The time-space logarithmic action is constructed in Bochner L2. It is an
exact isometry. Its actual Hilbert adjoint and dominated strong limits on
every fixed L2 test pass bounded weak velocities to the same generator.
No pointwise weak convergence of time slices is assumed.
-/

namespace YangMillsUniqueness.ClosedGroupTimeAction

noncomputable section
open MeasureTheory Geometry Filter ClosedGroupLogarithmLp ClosedGroupLogarithmCalculus
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    {μ : Measure Ω} (ν : Measure J) (G : ClosedMatrixGroup rank)

theorem memLp (Q : J → Value (μ := μ) G) (hQ : StronglyMeasurable Q)
    (V : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) :
    MemLp (fun t => logarithm G (Q t) (V t)) 2 ν :=
  (Lp.memLp V).congr_norm
    (stronglyMeasurable_logarithm G Q V hQ (Lp.stronglyMeasurable V)).aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_logarithm G (Q t) (V t)).symm)

def action (Q : J → Value (μ := μ) G) (hQ : StronglyMeasurable Q)
    (V : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν :=
  (memLp ν G Q hQ V).toLp (fun t => logarithm G (Q t) (V t))

theorem action_ae (Q : J → Value (μ := μ) G) (hQ : StronglyMeasurable Q)
    (V : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) :
    action ν G Q hQ V =ᵐ[ν] fun t => logarithm G (Q t) (V t) := MemLp.coeFn_toLp _

theorem norm_action (Q : J → Value (μ := μ) G) (hQ : StronglyMeasurable Q)
    (V : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) : ‖action ν G Q hQ V‖ = ‖V‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [action_ae ν G Q hQ V] with t ht
  rw [ht, norm_logarithm]

theorem inner_action (Q : J → Value (μ := μ) G) (hQ : StronglyMeasurable Q)
    (V W : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) :
    inner ℝ (action ν G Q hQ V) W = inner ℝ V
      (action ν G (fun t => inverse G (Q t)) ((continuous_inverse G).comp_stronglyMeasurable hQ) W) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [action_ae ν G Q hQ V,
    action_ae ν G (fun t => inverse G (Q t)) ((continuous_inverse G).comp_stronglyMeasurable hQ) W] with t hv hw
  rw [hv, hw]
  exact inner_logarithm G (Q t) (V t) (W t)

theorem tendsto_fixed_test
    (Q : ℕ → J → Value (μ := μ) G) (Q₀ : J → Value (μ := μ) G)
    (hQ : ∀ n, StronglyMeasurable (Q n)) (hQ₀ : StronglyMeasurable Q₀)
    (hlim : ∀ᵐ t ∂ν, Tendsto (fun n => Q n t) atTop (𝓝 (Q₀ t)))
    (Z : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) :
    Tendsto (fun n => action ν G (Q n) (hQ n) Z) atTop (𝓝 (action ν G Q₀ hQ₀ Z)) := by
  have hraw := BoundedMultiplierLimit.tendsto_l2_of_dominated_ae
    (fun n => (stronglyMeasurable_logarithm G (Q n) Z (hQ n) (Lp.stronglyMeasurable Z)).aestronglyMeasurable)
    (memLp ν G Q₀ hQ₀ Z) (Lp.memLp Z).norm
    (fun n => Eventually.of_forall fun t => by simpa only [norm_norm] using (norm_logarithm G (Q n t) (Z t)).le)
    (hlim.mono fun t ht => by
      simpa only [Function.comp_def] using
        ((continuous_logarithm (μ := μ) G).tendsto (Q₀ t, Z t)).comp (ht.prodMk_nhds tendsto_const_nhds))
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n t => logarithm G (Q n t) (Z t))
    (fun n => memLp ν G (Q n) (hQ n) Z) (fun t => logarithm G (Q₀ t) (Z t)) (memLp ν G Q₀ hQ₀ Z)).mpr hraw

theorem weak_action {l : Filter ℕ}
    (Q : ℕ → J → Value (μ := μ) G) (Q₀ : J → Value (μ := μ) G)
    (hQ : ∀ n, StronglyMeasurable (Q n)) (hQ₀ : StronglyMeasurable Q₀)
    (hlim : ∀ᵐ t ∂ν, Tendsto (fun n => Q n t) atTop (𝓝 (Q₀ t))) (hle : l ≤ atTop)
    {V : ℕ → Lp (Lp (MatrixFiber rank) 2 μ) 2 ν} {V₀ : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν} {C : ℝ}
    (hb : ∀ᶠ n in l, ‖V n‖ ≤ C)
    (hw : ∀ Z : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν,
      Tendsto (fun n => inner ℝ (V n) Z) l (𝓝 (inner ℝ V₀ Z)))
    (Z : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) :
    Tendsto (fun n => inner ℝ (action ν G (Q n) (hQ n) (V n)) Z) l
      (𝓝 (inner ℝ (action ν G Q₀ hQ₀ V₀) Z)) := by
  have hi (n : ℕ) := (continuous_inverse (μ := μ) G).comp_stronglyMeasurable (hQ n)
  have hi₀ := (continuous_inverse (μ := μ) G).comp_stronglyMeasurable hQ₀
  have htests := tendsto_fixed_test ν G (fun n t => inverse G (Q n t)) (fun t => inverse G (Q₀ t)) hi hi₀
    (hlim.mono fun t ht => ((continuous_inverse (μ := μ) G).tendsto (Q₀ t)).comp ht) Z
  have hp := WeakStrongPairing.tendsto hb hw (htests.mono_left hle)
  simp only [inner_action]
  exact hp

end
end YangMillsUniqueness.ClosedGroupTimeAction
