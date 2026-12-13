import YangMillsUniqueness.Spatial.GaugeForcing
import YangMillsUniqueness.Spatial.SmoothWeakGradient
import YangMillsUniqueness.Spatial.BallRellich
import YangMillsUniqueness.Gauge.ContinuousCurvatureTransfer
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# The L2 bound supplied by the first-order gauge relation

For an a.e. orthogonal measurable matrix field S and L2 connection
coefficient fields A and a, the actual field S a - A S has L2 norm at
most the sum of their L2 norms. The two multiplication operators are
Frobenius isometries, so the bound has no rank-dependent factor.

The spatial weak derivative equation is an explicit hypothesis in the
final corollaries; it is not deduced from orthogonality or measurability.
-/

namespace YangMillsUniqueness.Spatial.GaugeGradientBound
noncomputable section
open MeasureTheory Geometry Filter Set Metric
open WeakCoulombAlignment
open scoped ENNReal Matrix
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

/-- In finite dimension, right orthogonality also gives left orthogonality. -/
theorem transpose_orthogonal (S : MatrixFiber rank)
    (hS : S * MatrixFiber.transpose S = 1) :
    MatrixFiber.transpose S * MatrixFiber.transpose (MatrixFiber.transpose S) = 1 := by
  rw [MatrixFiber.transpose_transpose]
  change (MatrixFiber.toMatrix S)ᵀ * MatrixFiber.toMatrix S = 1
  exact mul_eq_one_comm.mp hS

/-- The coordinate expression in dS = S a - A S. -/
def firstOrder (S : MatrixFiber rank) (A a : CoefficientFiber rank) :
    CoefficientFiber rank := WithLp.toLp 2 (fun i => S * a i - A i * S)

@[simp] theorem firstOrder_apply (S : MatrixFiber rank) (A a : CoefficientFiber rank)
    (i : Fin 4) : firstOrder S A a i = S * a i - A i * S := rfl

theorem firstOrder_eq_action (S : MatrixFiber rank) (A a : CoefficientFiber rank) :
    firstOrder S A a =
      GaugeForcing.action (MatrixFiber.transpose S) 1 a - GaugeForcing.action 1 S A := by
  ext i
  simp only [firstOrder_apply, PiLp.sub_apply, GaugeForcing.action_apply,
    MatrixFiber.transpose_transpose, MatrixFiber.transpose_one, one_mul, mul_one]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem transpose_measurable {S : X → MatrixFiber rank}
    (hSm : AEStronglyMeasurable S μ) :
    AEStronglyMeasurable (fun x => MatrixFiber.transpose (S x)) μ :=
  MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable hSm

private theorem one_orthogonal :
    ∀ᵐ _x : X ∂μ, (1 : MatrixFiber rank) * MatrixFiber.transpose 1 = 1 :=
  Eventually.of_forall fun _ => by simp only [MatrixFiber.transpose_one, mul_one]

/-- Left multiplication by the supplied orthogonal gauge, as an actual L2 class. -/
def leftLp {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (a : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 2 μ :=
  GaugeForcing.toLp (transpose_measurable hSm) aestronglyMeasurable_const
    (hS.mono fun x hx => transpose_orthogonal (S x) hx) one_orthogonal a

/-- Right multiplication by the supplied orthogonal gauge, as an actual L2 class. -/
def rightLp {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 2 μ :=
  GaugeForcing.toLp aestronglyMeasurable_const hSm one_orthogonal hS A

theorem leftLp_ae {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (a : Lp (CoefficientFiber rank) 2 μ) :
    leftLp hSm hS a =ᵐ[μ]
      fun x => GaugeForcing.action (MatrixFiber.transpose (S x)) 1 (a x) :=
  GaugeForcing.toLp_ae _ _ _ _ _

theorem rightLp_ae {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A : Lp (CoefficientFiber rank) 2 μ) :
    rightLp hSm hS A =ᵐ[μ] fun x => GaugeForcing.action 1 (S x) (A x) :=
  GaugeForcing.toLp_ae _ _ _ _ _

theorem norm_leftLp {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (a : Lp (CoefficientFiber rank) 2 μ) : ‖leftLp hSm hS a‖ = ‖a‖ :=
  GaugeForcing.norm_toLp _ _ _ _ _

theorem norm_rightLp {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A : Lp (CoefficientFiber rank) 2 μ) : ‖rightLp hSm hS A‖ = ‖A‖ :=
  GaugeForcing.norm_toLp _ _ _ _ _

/-- The actual L2 candidate supplied by the gauge relation. -/
def gradientLp {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A a : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 2 μ :=
  leftLp hSm hS a - rightLp hSm hS A

theorem gradientLp_ae {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A a : Lp (CoefficientFiber rank) 2 μ) :
    gradientLp hSm hS A a =ᵐ[μ] fun x => firstOrder (S x) (A x) (a x) := by
  filter_upwards [Lp.coeFn_sub (leftLp hSm hS a) (rightLp hSm hS A),
    leftLp_ae hSm hS a, rightLp_ae hSm hS A] with x hsub hl hr
  change (leftLp hSm hS a - rightLp hSm hS A) x = _
  rw [hsub, Pi.sub_apply, hl, hr, firstOrder_eq_action]

theorem norm_gradientLp_le {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A a : Lp (CoefficientFiber rank) 2 μ) :
    ‖gradientLp hSm hS A a‖ ≤ ‖a‖ + ‖A‖ := by
  exact (norm_sub_le _ _).trans_eq (by rw [norm_leftLp, norm_rightLp])

theorem firstOrder_memLp {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A a : Lp (CoefficientFiber rank) 2 μ) :
    MemLp (fun x => firstOrder (S x) (A x) (a x)) 2 μ :=
  (memLp_congr_ae (gradientLp_ae hSm hS A a)).mp (Lp.memLp (gradientLp hSm hS A a))

/-- Any existing L2 derivative satisfying the actual a.e. gauge equation
inherits the bound; there is no derivative norm hypothesis. -/
theorem norm_le_of_ae_firstOrder {S : X → MatrixFiber rank}
    (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)
    (A a D : Lp (CoefficientFiber rank) 2 μ)
    (hD : D =ᵐ[μ] fun x => firstOrder (S x) (A x) (a x)) :
    ‖D‖ ≤ ‖a‖ + ‖A‖ := by
  have heq : D = gradientLp hSm hS A a :=
    Lp.ext (hD.trans (gradientLp_ae hSm hS A a).symm)
  rw [heq]
  exact norm_gradientLp_le hSm hS A a

section Spatial
variable {U : Set Domain} {S : Domain → MatrixFiber rank}

/-- A supplied distributional first-order equation is realized by the
constructed L2 gradient. This only changes a.e. representatives. -/
theorem weakGradient_gradientLp
    (hSm : AEStronglyMeasurable S (domainMeasure U))
    (hS : ∀ᵐ x ∂domainMeasure U, S x * MatrixFiber.transpose (S x) = 1)
    (A a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hweak : WeakGradient U S (fun x => firstOrder (S x) (A x) (a x))) :
    WeakGradient U S (gradientLp hSm hS A a) :=
  SmoothWeakGradient.weakGradient_congr hweak (EventuallyEq.refl _ _)
    (gradientLp_ae hSm hS A a).symm

/-- The exact gradient-existence input used in spatial Rellich compactness,
derived from the genuine gauge equation and the connection L2 bounds. -/
theorem exists_weakGradient_norm_le
    (hSm : AEStronglyMeasurable S (domainMeasure U))
    (hS : ∀ᵐ x ∂domainMeasure U, S x * MatrixFiber.transpose (S x) = 1)
    (A a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hweak : WeakGradient U S (fun x => firstOrder (S x) (A x) (a x))) :
    ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U S D ∧ ‖D‖ ≤ ‖a‖ + ‖A‖ :=
  ⟨gradientLp hSm hS A a, weakGradient_gradientLp hSm hS A a hweak,
    norm_gradientLp_le hSm hS A a⟩

end Spatial

/-- Compactness inputs come directly from the actual connection fields:
orthogonality supplies the pointwise bound, and the weak first-order gauge
equation supplies the L2 gradient, with no separate derivative bound. -/
theorem totallyBounded_of_connection_bounds (x₀ : Domain) {R C c : ℝ}
    (hR : 0 < R)
    (S : Set (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))))
    (horth : ∀ q ∈ S, ∀ᵐ x ∂domainMeasure (ball x₀ R),
      q x * MatrixFiber.transpose (q x) = 1)
    (hconnection : ∀ q ∈ S,
      ∃ A a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
        ‖A‖ ≤ C ∧ ‖a‖ ≤ c ∧
          WeakGradient (ball x₀ R) q (fun x => firstOrder (q x) (A x) (a x))) :
    TotallyBounded S := by
  apply BallRellich.totallyBounded_of_uniform_bounds x₀ hR
    (norm_nonneg (1 : MatrixFiber rank)) S
  · intro q hq
    exact (horth q hq).mono fun x hx =>
      (Gauge.ContinuousCurvatureTransfer.norm_eq_identity_of_orthogonal (q x) hx).le
  · intro q hq
    obtain ⟨A, a, hA, ha, hweak⟩ := hconnection q hq
    obtain ⟨D, hD, hnorm⟩ := exists_weakGradient_norm_le
      (Lp.aestronglyMeasurable q) (horth q hq) A a hweak
    exact ⟨D, hD, hnorm.trans (add_le_add ha hA)⟩

/-- The compact spatial node closure follows from bounded physical and
local connection fields and their actual distributional gauge relation.
Construction of those gauges and that relation remains a separate input. -/
theorem isCompact_closure_of_connection_bounds (x₀ : Domain) {R C c : ℝ}
    (hR : 0 < R)
    (S : Set (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))))
    (horth : ∀ q ∈ S, ∀ᵐ x ∂domainMeasure (ball x₀ R),
      q x * MatrixFiber.transpose (q x) = 1)
    (hconnection : ∀ q ∈ S,
      ∃ A a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
        ‖A‖ ≤ C ∧ ‖a‖ ≤ c ∧
          WeakGradient (ball x₀ R) q (fun x => firstOrder (q x) (A x) (a x))) :
    IsCompact (closure S) :=
  (totallyBounded_of_connection_bounds x₀ hR S horth hconnection).closure.isCompact_of_isClosed
    isClosed_closure

end
end YangMillsUniqueness.Spatial.GaugeGradientBound
