import YangMillsUniqueness.Gauge.ExponentialGaugeVariation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Stationarity derived from the constructed weak gauge minimizer

Actual admissible exponential variations give a quadratic Hilbert norm
comparison. Fermat's theorem forces orthogonality against (dψ)V for
every smooth scalar potential, including those nonzero on the boundary,
and every exponential direction in the specified target. This proves
stationarity in those directions, rather than assuming an Euler equation.
Identification of all Lie-algebra tests and critical regularity remain.
-/

namespace YangMillsUniqueness.Gauge.VariationalGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ} {c : Domain} {r : ℝ} {G : Set (MatrixFiber rank)}
    (hMul : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1)

/-- The weak Euler identity in every actual exponential direction, with
smooth boundary-sensitive scalar tests. -/
def ExponentialStationary (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) : Prop :=
  ∀ V : MatrixFiber rank, ExponentialDirection G V →
    ∀ (ψ : Domain → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ),
      inner ℝ a (directionGradient c r ψ (hψ.of_le (by simp)) V) = 0

include hMul in
theorem inner_directionGradient_eq_zero_of_minimizer (hr : 0 < r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S.val D)
    (hmin : ∀ (T : Value c r G) (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
      WeakGradient (ball c r) T.val E → ‖residual horth A S D‖ ≤ ‖residual horth A T E‖) :
    ExponentialStationary (G := G) (transformed horth A S D) := by
  intro V hV ψ hψ
  let a := transformed horth A S D
  let B := directionGradient c r ψ (hψ.of_le (by simp)) V
  have hline (t : ℝ) : ‖a‖ ≤ ‖a + t • B‖ := by
    calc
      ‖a‖ = ‖residual horth A S D‖ := norm_transformed horth A S D
      _ ≤ ‖residual horth A (exponentialValue hMul S V hV ψ hψ t)
          (exponentialGradient S D V ψ hψ t)‖ :=
        hmin _ _ (weakGradient_exponential hMul hr S D hw V hV ψ hψ t)
      _ = ‖a + t • B‖ := norm_residual_exponential hMul horth A S D V hV ψ hψ t
  have hm : IsLocalMin (fun t : ℝ => ‖a + t • B‖ ^ 2) 0 := by
    apply Eventually.of_forall
    intro t
    simp only [zero_smul, add_zero]
    nlinarith [hline t, norm_nonneg a, norm_nonneg (a + t • B)]
  have hd : HasDerivAt (fun t : ℝ => ‖a + t • B‖ ^ 2) (2 * inner ℝ a B) 0 := by
    have hl : HasDerivAt (fun t : ℝ => a + t • B) B 0 := by
      simpa only [one_smul, zero_add, Pi.add_def, id_eq] using
        (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).smul_const B)
    simpa only [zero_smul, add_zero] using hl.norm_sq
  have hz := hm.hasDerivAt_eq_zero hd
  linarith

/-- This is the literal integral identity for the rank-one matrix
potential ψV, without any boundary vanishing requirement on ψ. -/
theorem integral_direction_eq_zero
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (ha : ExponentialStationary (G := G) a)
    (V : MatrixFiber rank) (hV : ExponentialDirection G V)
    (ψ : Domain → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Integrable (fun x => inner ℝ (a x)
      (WithLp.toLp 2 (fun i => testDerivative ψ x i • V))) (domainMeasure (ball c r)) ∧
      (∫ x, inner ℝ (a x) (WithLp.toLp 2 (fun i => testDerivative ψ x i • V))
        ∂domainMeasure (ball c r)) = 0 := by
  let B := directionGradient c r ψ (hψ.of_le (by simp)) V
  have he : B =ᵐ[domainMeasure (ball c r)]
      fun x => WithLp.toLp 2 (fun i => testDerivative ψ x i • V) := by
    filter_upwards [directionGradient_ae (c := c) (r := r) ψ (hψ.of_le (by simp)) V] with x hx
    ext i
    exact hx i
  have hi := (L2.integrable_inner (𝕜 := ℝ) a B).congr
    (he.mono fun _ hx => congrArg (inner ℝ (a _)) hx)
  refine ⟨hi, ?_⟩
  have hz := ha V hV ψ hψ
  rw [L2.inner_def] at hz
  exact (integral_congr_ae (he.mono fun _ hx => congrArg (inner ℝ (a _)) hx)).symm.trans hz

include hMul in
/-- Existence and stationarity are conclusions for the same constructed
weak gauge map. The remaining full Lie-algebra and Coulomb realization
is not hidden in the hypotheses as a stationary-gauge existence premise. -/
theorem exists_stationary_transformed (hr : 0 < r) (hG : IsCompact G)
    (hOne : (1 : MatrixFiber rank) ∈ G)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∃ (S : Value c r G)
      (D a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
      WeakGradient (ball c r) S.val D ∧ ‖a‖ ≤ ‖A‖ ∧ ‖D‖ ≤ 2 * ‖A‖ ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
        D x i = S.val x * a x i - A x i*S.val x) ∧
      ExponentialStationary (G := G) a ∧
      ∀ (T : Value c r G) (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
        WeakGradient (ball c r) T.val E → ‖a‖ ≤ ‖transformed horth A T E‖ := by
  obtain ⟨S, D, hw, hb, hd, hm⟩ := exists_minimizer horth hr hG hOne A
  refine ⟨S, D, transformed horth A S D, hw, ?_, hd, gauge_equation horth A S D,
    inner_directionGradient_eq_zero_of_minimizer hMul horth hr A S D hw hm, ?_⟩
  · simpa only [norm_transformed] using hb
  · intro T E hE
    simpa only [norm_transformed] using hm T E hE

end
end YangMillsUniqueness.Gauge.VariationalGauge
