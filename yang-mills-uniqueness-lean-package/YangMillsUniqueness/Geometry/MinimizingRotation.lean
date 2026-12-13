import YangMillsUniqueness.Geometry.MatrixFiber
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Order.Compact

/-!
# Constant minimizers and the variance estimate

For a probability measure, a square-integrable Hilbert-space-valued map
has the exact variance decomposition around its Bochner mean. If the map
lies almost everywhere in a nonempty compact set, a constant from that
set minimizes its squared distance and has error at most twice the
mean-square oscillation. Specializing the Hilbert space to MatrixFiber
is the minimizing-rotation ingredient of the discrete gauge construction.
No temporal compactness or weak gauge construction is asserted here.
-/

namespace YangMillsUniqueness.Geometry
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

namespace MinimizingRotation

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [IsProbabilityMeasure μ]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The Bochner mean for a probability measure. -/
def mean (q : X → E) : E := ∫ x, q x ∂μ

/-- The actual integral squared distance to a constant. -/
def error (q : X → E) (c : E) : ℝ := ∫ x, ‖q x - c‖ ^ 2 ∂μ

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem integrable_error {q : X → E} (hq : MemLp q 2 μ) (c : E) :
    Integrable (fun x => ‖q x - c‖ ^ 2) μ := by
  have h := hq.sub (memLp_const c)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

/-- Expansion of the integrated square, with all terms integrable. -/
theorem error_expansion {q : X → E} (hq : MemLp q 2 μ) (c : E) :
    error μ q c = (∫ x, ‖q x‖ ^ 2 ∂μ) - 2 * ⟪mean μ q, c⟫ + ‖c‖ ^ 2 := by
  have hqi : Integrable q μ := hq.integrable (by norm_num)
  have hsq : Integrable (fun x => ‖q x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hin : Integrable (fun x => ⟪q x, c⟫) μ := hqi.inner_const c
  have hint : (∫ x, ⟪q x, c⟫ ∂μ) = ⟪mean μ q, c⟫ := by
    calc
      (∫ x, ⟪q x, c⟫ ∂μ) = ∫ x, ⟪c, q x⟫ ∂μ :=
        integral_congr_ae (ae_of_all μ fun x => real_inner_comm _ _)
      _ = ⟪c, mean μ q⟫ := integral_inner hqi c
      _ = _ := real_inner_comm _ _
  have ha := integral_add (hsq.sub (hin.const_mul 2)) (integrable_const (‖c‖ ^ 2))
  simp only [Pi.sub_apply] at ha
  unfold error
  simp_rw [norm_sub_sq_real]
  rw [ha, integral_sub hsq (hin.const_mul 2), integral_const_mul, hint, integral_const]
  simp

/-- Exact Hilbert-space variance decomposition; it is proved from the
integrated square expansion, not assumed as an interface field. -/
theorem variance_decomposition {q : X → E} (hq : MemLp q 2 μ) (c : E) :
    error μ q c = error μ q (mean μ q) + ‖mean μ q - c‖ ^ 2 := by
  rw [error_expansion μ hq c, error_expansion μ hq (mean μ q), norm_sub_sq_real,
    real_inner_self_eq_norm_sq]
  ring

omit [CompleteSpace E] in
/-- Squared distance to a compact-set minimizer is bounded by the actual
variance, since the map itself lies in that set almost everywhere. -/
theorem mean_distance_le_variance {q : X → E} (hq : MemLp q 2 μ)
    {G : Set E} (hG : ∀ᵐ x ∂μ, q x ∈ G) (c : E)
    (hmin : ∀ b ∈ G, ‖mean μ q - c‖ ^ 2 ≤ ‖mean μ q - b‖ ^ 2) :
    ‖mean μ q - c‖ ^ 2 ≤ error μ q (mean μ q) := by
  have hp : ∀ᵐ x ∂μ, ‖mean μ q - c‖ ^ 2 ≤ ‖q x - mean μ q‖ ^ 2 := by
    filter_upwards [hG] with x hx
    simpa only [norm_sub_rev (mean μ q) (q x)] using hmin (q x) hx
  have hi := integral_mono_ae (integrable_const (‖mean μ q - c‖ ^ 2))
    (integrable_error μ hq (mean μ q)) hp
  simpa only [integral_const, probReal_univ, one_smul, error] using hi

/-- The factor two in the minimizing-rotation Poincare estimate. -/
theorem error_le_twice_variance {q : X → E} (hq : MemLp q 2 μ)
    {G : Set E} (hG : ∀ᵐ x ∂μ, q x ∈ G) (c : E)
    (hmin : ∀ b ∈ G, error μ q c ≤ error μ q b) :
    error μ q c ≤ 2 * error μ q (mean μ q) := by
  have hm : ∀ b ∈ G, ‖mean μ q - c‖ ^ 2 ≤ ‖mean μ q - b‖ ^ 2 := by
    intro b hb
    have h := hmin b hb
    rw [variance_decomposition μ hq c, variance_decomposition μ hq b] at h
    linarith
  have hd := mean_distance_le_variance μ hq hG c hm
  rw [variance_decomposition μ hq c]
  linarith

/-- Existence of a genuine constant minimizer in any compact target set,
and its quantitative factor-two variance bound. -/
theorem exists_minimizing_constant {q : X → E} (hq : MemLp q 2 μ)
    {G : Set E} (hcompact : IsCompact G) (hG : ∀ᵐ x ∂μ, q x ∈ G) :
    ∃ c ∈ G, (∀ b ∈ G, error μ q c ≤ error μ q b) ∧
      error μ q c ≤ 2 * error μ q (mean μ q) := by
  have hnonempty : G.Nonempty := by
    obtain ⟨x, hx⟩ := hG.exists
    exact ⟨q x, hx⟩
  have hc : ContinuousOn (fun c : E => ‖mean μ q - c‖ ^ 2) G :=
    ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
  obtain ⟨c, hcG, hmin⟩ := hcompact.exists_isMinOn hnonempty hc
  have hm : ∀ b ∈ G, error μ q c ≤ error μ q b := by
    intro b hb
    rw [variance_decomposition μ hq c, variance_decomposition μ hq b]
    exact add_le_add_right (hmin hb) _
  exact ⟨c, hcG, hm, error_le_twice_variance μ hq hG c hm⟩

/-- The actual real-matrix instance used by the local gauge construction.
The measure is normalized spatial volume; Frobenius is the exact fibre
norm. Group multiplication is not needed until the subsequent rotation. -/
theorem exists_minimizing_matrix {rank : ℕ}
    {q : X → MatrixFiber rank} (hq : MemLp q 2 μ)
    {G : Set (MatrixFiber rank)} (hcompact : IsCompact G)
    (hG : ∀ᵐ x ∂μ, q x ∈ G) :
    ∃ c ∈ G, (∀ b ∈ G,
      (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤ (∫ x, ‖q x - b‖ ^ 2 ∂μ)) ∧
      (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤
        2 * (∫ x, ‖q x - (∫ y, q y ∂μ)‖ ^ 2 ∂μ) :=
  exists_minimizing_constant μ hq hcompact hG

end MinimizingRotation
end
end YangMillsUniqueness.Geometry
