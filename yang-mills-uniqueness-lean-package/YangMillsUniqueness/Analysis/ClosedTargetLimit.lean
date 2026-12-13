import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

/-!
# Closed target constraints survive strong Lp limits

A compact-group-valued step interpolation is not affine. Its L2 distance
from the continuous affine interpolation tends to zero, so both have the
same strong limit. The results below prove that this limit retains the
closed target constraint. They do not incorrectly assert that the affine
approximations are group-valued or intersect uncountably many null sets.
-/

namespace YangMillsUniqueness.ClosedTargetLimit
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A strong Lp limit is almost everywhere in the same closed target.
The almost-everywhere convergent subsequence is extracted internally. -/
theorem ae_mem_of_tendsto {G : Set E} (hG : IsClosed G)
    {f : ℕ → Lp E p μ} {g : Lp E p μ}
    (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ G) (hlim : Tendsto f atTop (𝓝 g)) :
    ∀ᵐ x ∂μ, g x ∈ G := by
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n, f n x ∈ G := ae_all_iff.mpr hf
  filter_upwards [hns, hall] with x hx hmem
  exact hG.mem_of_tendsto hx (Eventually.of_forall fun n => hmem (ns n))

/-- The collection of almost-everywhere closed-target-valued fields is
closed in the actual Lp norm topology. -/
theorem isClosed_ae_mem {G : Set E} (hG : IsClosed G) :
    IsClosed {f : Lp E p μ | ∀ᵐ x ∂μ, f x ∈ G} := by
  apply IsSeqClosed.isClosed
  intro f g hf hlim
  exact ae_mem_of_tendsto hG hf hlim

/-- Two sequences whose distance tends to zero have the same limit. -/
theorem tendsto_of_sub_tendsto_zero {f step : ℕ → Lp E p μ} {g : Lp E p μ}
    (hf : Tendsto f atTop (𝓝 g))
    (herr : Tendsto (fun n => step n - f n) atTop (𝓝 0)) :
    Tendsto step atTop (𝓝 g) := by
  have h := herr.add hf
  simpa only [sub_add_cancel, zero_add] using h

/-- The group-valued step sequence transfers its constraint to the limit
of nearby affine paths. No target condition on the affine paths is used. -/
theorem ae_mem_of_nearby_target_sequence {G : Set E} (hG : IsClosed G)
    {f step : ℕ → Lp E p μ} {g : Lp E p μ}
    (hstep : ∀ n, ∀ᵐ x ∂μ, step n x ∈ G)
    (hf : Tendsto f atTop (𝓝 g))
    (herr : Tendsto (fun n => step n - f n) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, g x ∈ G :=
  ae_mem_of_tendsto hG hstep (tendsto_of_sub_tendsto_zero hf herr)

/-- Quantitative affine/step error bounds suffice; convergence of the
step fields is a conclusion, not an extra hypothesis. -/
theorem ae_mem_of_nearby_target_bound {G : Set E} (hG : IsClosed G)
    {f step : ℕ → Lp E p μ} {g : Lp E p μ} {error : ℕ → ℝ}
    (hstep : ∀ n, ∀ᵐ x ∂μ, step n x ∈ G)
    (hf : Tendsto f atTop (𝓝 g))
    (herr : ∀ n, ‖step n - f n‖ ≤ error n)
    (herror : Tendsto error atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, g x ∈ G := by
  apply ae_mem_of_nearby_target_sequence hG hstep hf
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) herr herror

/-- The result holds at each time. This formulation does not replace
time-dependent null sets by an unproved common null set. -/
theorem ae_mem_at_each_time_of_nearby_target_bound
    {T : Type*} {G : Set E} (hG : IsClosed G)
    {f step : ℕ → T → Lp E p μ} {g : T → Lp E p μ} {error : ℕ → ℝ}
    (hstep : ∀ n t, ∀ᵐ x ∂μ, step n t x ∈ G)
    (hf : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (herr : ∀ n t, ‖step n t - f n t‖ ≤ error n)
    (herror : Tendsto error atTop (𝓝 0)) :
    ∀ t, ∀ᵐ x ∂μ, g t x ∈ G := by
  intro t
  exact ae_mem_of_nearby_target_bound hG (fun n => hstep n t) (hf t)
    (fun n => herr n t) herror

end YangMillsUniqueness.ClosedTargetLimit
