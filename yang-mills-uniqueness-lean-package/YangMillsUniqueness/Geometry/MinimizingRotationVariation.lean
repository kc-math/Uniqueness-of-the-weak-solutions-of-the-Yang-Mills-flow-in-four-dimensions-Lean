import YangMillsUniqueness.Geometry.MinimizingRotation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First variation of the minimizing constant

The variance decomposition turns the actual integrated squared distance
into a finite-dimensional squared-distance minimization. Fermat's theorem
along an actual differentiable target-valued curve then proves stationarity.
The finite-measure theorem normalizes the measure and cancels its positive
mass; it also handles zero measure separately.

For an orthogonal minimizing matrix, right normalization of the relative
gauge gives the integral orthogonality of its discrete increment. The
curve in the target is explicit input: this module does not construct
Lie-group exponential curves or identify an abstract Lie algebra.
-/

namespace YangMillsUniqueness.Geometry
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

namespace MinimizingRotationVariation

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Stationarity is derived from minimizing the actual Bochner error,
using the proved variance decomposition and a genuine curve derivative. -/
theorem inner_mean_sub_eq_zero_of_minimizing_curve
    (μ : Measure X) [IsProbabilityMeasure μ]
    {q : X → E} (hq : MemLp q 2 μ) {G : Set E} {c v : E}
    (hmin : ∀ b ∈ G, (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤ (∫ x, ‖q x - b‖ ^ 2 ∂μ))
    (γ : ℝ → E) (hγ0 : γ 0 = c)
    (hγG : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ G) (hγ : HasDerivAt γ v 0) :
    ⟪MinimizingRotation.mean μ q - c, v⟫ = 0 := by
  have hm : IsLocalMin (fun t => ‖MinimizingRotation.mean μ q - γ t‖ ^ 2) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖MinimizingRotation.mean μ q - γ 0‖ ^ 2 ≤ ‖MinimizingRotation.mean μ q - γ t‖ ^ 2
    filter_upwards [hγG] with t ht
    have h := hmin (γ t) ht
    change MinimizingRotation.error μ q c ≤ MinimizingRotation.error μ q (γ t) at h
    rw [MinimizingRotation.variance_decomposition μ hq c,
      MinimizingRotation.variance_decomposition μ hq (γ t)] at h
    rw [hγ0]
    linarith
  have hd : HasDerivAt (fun t => ‖MinimizingRotation.mean μ q - γ t‖ ^ 2)
      (-(2 * ⟪MinimizingRotation.mean μ q - c, v⟫)) 0 := by
    simpa only [Pi.sub_apply, hγ0, zero_sub, inner_neg_right, mul_neg] using
      ((hasDerivAt_const (0 : ℝ) (MinimizingRotation.mean μ q)).sub hγ).norm_sq
  have hz := hm.hasDerivAt_eq_zero hd
  linarith

/-- Equivalent integrated stationarity for normalized spatial volume. -/
theorem integral_inner_sub_eq_zero_of_minimizing_curve_probability
    (μ : Measure X) [IsProbabilityMeasure μ]
    {q : X → E} (hq : MemLp q 2 μ) {G : Set E} {c v : E}
    (hmin : ∀ b ∈ G, (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤ (∫ x, ‖q x - b‖ ^ 2 ∂μ))
    (γ : ℝ → E) (hγ0 : γ 0 = c)
    (hγG : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ G) (hγ : HasDerivAt γ v 0) :
    (∫ x, ⟪q x - c, v⟫ ∂μ) = 0 := by
  have hqi : Integrable q μ := hq.integrable (by norm_num)
  have hsub : Integrable (fun x => q x - c) μ := hqi.sub (integrable_const c)
  calc
    (∫ x, ⟪q x - c, v⟫ ∂μ) = ∫ x, ⟪v, q x - c⟫ ∂μ :=
      integral_congr_ae (ae_of_all μ fun x => real_inner_comm _ _)
    _ = ⟪v, (∫ x, q x ∂μ) - c⟫ := by
      rw [integral_inner hsub, integral_sub hqi (integrable_const c)]
      simp only [integral_const, probReal_univ, one_smul]
    _ = ⟪MinimizingRotation.mean μ q - c, v⟫ := real_inner_comm _ _
    _ = 0 := inner_mean_sub_eq_zero_of_minimizing_curve μ hq hmin γ hγ0 hγG hγ

/-- First variation for arbitrary finite volume, including zero measure.
No stationarity premise or differentiation-under-the-integral hypothesis
is supplied. -/
theorem integral_inner_sub_eq_zero_of_minimizing_curve
    (μ : Measure X) [IsFiniteMeasure μ]
    {q : X → E} (hq : MemLp q 2 μ) {G : Set E} {c v : E}
    (hmin : ∀ b ∈ G, (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤ (∫ x, ‖q x - b‖ ^ 2 ∂μ))
    (γ : ℝ → E) (hγ0 : γ 0 = c)
    (hγG : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ G) (hγ : HasDerivAt γ v 0) :
    (∫ x, ⟪q x - c, v⟫ ∂μ) = 0 := by
  by_cases hμ : μ = 0
  · simp [hμ]
  let : NeZero μ := ⟨hμ⟩
  let ν : Measure X := (μ univ)⁻¹ • μ
  have hm0 : μ univ ≠ 0 := NeZero.ne _
  have hmt : μ univ ≠ ∞ := measure_ne_top _ _
  have hinv0 : (μ univ)⁻¹ ≠ 0 := by simp [hmt]
  have hinvt : (μ univ)⁻¹ ≠ ∞ := by simpa using hm0
  have hνq : MemLp q 2 ν := hq.smul_measure hinvt
  have hνmin : ∀ b ∈ G,
      (∫ x, ‖q x - c‖ ^ 2 ∂ν) ≤ (∫ x, ‖q x - b‖ ^ 2 ∂ν) := by
    intro b hb
    simp only [ν, integral_smul_measure, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmin b hb) ENNReal.toReal_nonneg
  have hz := integral_inner_sub_eq_zero_of_minimizing_curve_probability
    ν hνq hνmin γ hγ0 hγG hγ
  rw [integral_smul_measure, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (ENNReal.toReal_pos hinv0 hinvt))

section Matrix
variable {rank : ℕ}

/-- Orthogonal right normalization transports the exact first variation to
the identity. The supplied curve is through 1 and its right translate by
`c` stays in the target near zero. This applies in particular to a genuine
Lie-subgroup curve, when such a curve has been separately constructed. -/
theorem integral_inner_normalized_sub_eq_zero
    (μ : Measure X) [IsFiniteMeasure μ]
    {q : X → MatrixFiber rank} (hq : MemLp q 2 μ)
    {G : Set (MatrixFiber rank)} {c ξ : MatrixFiber rank}
    (hmin : ∀ b ∈ G, (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤ (∫ x, ‖q x - b‖ ^ 2 ∂μ))
    (hc : c * MatrixFiber.transpose c = 1)
    (η : ℝ → MatrixFiber rank) (hη0 : η 0 = 1)
    (hηG : ∀ᶠ t in 𝓝 (0 : ℝ), η t * c ∈ G) (hη : HasDerivAt η ξ 0) :
    (∫ x, ⟪q x * MatrixFiber.transpose c - 1, ξ⟫ ∂μ) = 0 := by
  have hd : HasDerivAt (fun t => η t * c) (ξ * c) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
      Reuse.realMultiplication_apply] using
      (Reuse.realMultiplication.flip c).hasFDerivAt.comp_hasDerivAt 0 hη
  have hz := integral_inner_sub_eq_zero_of_minimizing_curve μ hq hmin
    (fun t => η t * c) (by simp only [hη0, one_mul]) hηG hd
  have hp (x : X) : ⟪q x * MatrixFiber.transpose c - 1, ξ⟫ = ⟪q x - c, ξ * c⟫ := by
    calc
      ⟪q x * MatrixFiber.transpose c - 1, ξ⟫ = ⟪(q x - c) * MatrixFiber.transpose c, ξ⟫ := by
        rw [sub_mul, hc]
      _ = ⟪ξ, (q x - c) * MatrixFiber.transpose c⟫ := real_inner_comm _ _
      _ = ⟪ξ * c, q x - c⟫ := (MatrixFiber.inner_mul_right ξ c (q x - c)).symm
      _ = _ := real_inner_comm _ _
  exact (integral_congr_ae (ae_of_all μ hp)).trans hz

/-- The normalized discrete difference quotient has zero integrated
pairing with every direction supplied by such an actual target curve.
For time discretization `τ` is the positive step size. -/
theorem integral_inner_discrete_increment_eq_zero
    (μ : Measure X) [IsFiniteMeasure μ]
    {q : X → MatrixFiber rank} (hq : MemLp q 2 μ)
    {G : Set (MatrixFiber rank)} {c ξ : MatrixFiber rank}
    (hmin : ∀ b ∈ G, (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤ (∫ x, ‖q x - b‖ ^ 2 ∂μ))
    (hc : c * MatrixFiber.transpose c = 1)
    (η : ℝ → MatrixFiber rank) (hη0 : η 0 = 1)
    (hηG : ∀ᶠ t in 𝓝 (0 : ℝ), η t * c ∈ G) (hη : HasDerivAt η ξ 0)
    (τ : ℝ) :
    (∫ x, ⟪τ⁻¹ • (q x * MatrixFiber.transpose c - 1), ξ⟫ ∂μ) = 0 := by
  simp only [real_inner_smul_left, integral_const_mul,
    integral_inner_normalized_sub_eq_zero μ hq hmin hc η hη0 hηG hη, mul_zero]


/-- A finite orthogonal increment need not itself be skew symmetric. Its
symmetric defect is exactly quadratic, which must be controlled separately
when passing from discrete mean orthogonality to a Lie-algebra-valued limit. -/
theorem orthogonal_increment_symmetric_defect (Q : MatrixFiber rank)
    (hQ : MatrixFiber.transpose Q * Q = 1) :
    (Q - 1) + MatrixFiber.transpose (Q - 1) =
      -(MatrixFiber.transpose (Q - 1) * (Q - 1)) := by
  have ht : MatrixFiber.transpose (Q - 1) = MatrixFiber.transpose Q - 1 := by
    simp only [sub_eq_add_neg, MatrixFiber.transpose_add,
      MatrixFiber.transpose_neg, MatrixFiber.transpose_one]
  rw [ht, sub_mul, mul_sub, hQ, mul_one, one_mul]
  abel

end Matrix
end MinimizingRotationVariation
end
end YangMillsUniqueness.Geometry
