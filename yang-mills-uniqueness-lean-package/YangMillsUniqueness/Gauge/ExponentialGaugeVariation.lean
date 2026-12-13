import YangMillsUniqueness.Gauge.VariationalMinimizer
import YangMillsUniqueness.Spatial.SmoothMatrixMultiplier
import YangMillsUniqueness.Geometry.MatrixExponential

/-!
# Actual admissible exponential gauge variations

For every one-parameter exponential lying in the target, right
multiplication by exp(t ψ V) preserves the target constraint and the
actual W1,2 derivative equation. Its residual energy equals the norm of
the affine L2 field a + t(dψ)V exactly. No differentiating a rough
connection under an integral is needed.
-/

namespace YangMillsUniqueness.Gauge.VariationalGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball_variation (c : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable {rank : ℕ} {c : Domain} {r : ℝ} {G : Set (MatrixFiber rank)}

/-- The full exponential curve lies in the specified matrix target. -/
def ExponentialDirection (G : Set (MatrixFiber rank)) (V : MatrixFiber rank) : Prop :=
  ∀ s : ℝ, NormedSpace.exp (s • V) ∈ G

variable (hMul : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)

def exponentialValue (S : Value c r G) (V : MatrixFiber rank) (hV : ExponentialDirection G V)
    (ψ : Domain → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (t : ℝ) : Value c r G := by
  let Q := MatrixExponential.field V ψ t
  have hQ := MatrixExponential.contDiff_field V hψ t
  refine ⟨SmoothMatrixMultiplier.rightValue c r Q hQ.continuous S.val, ?_⟩
  filter_upwards [SmoothMatrixMultiplier.rightValue_ae c r Q hQ.continuous S.val,
    S.property] with x hx hS
  rw [hx]
  exact hMul _ hS _ (hV (t * ψ x))

theorem exponentialValue_ae (S : Value c r G) (V : MatrixFiber rank) (hV : ExponentialDirection G V)
    (ψ : Domain → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (t : ℝ) :
    (exponentialValue hMul S V hV ψ hψ t).val =ᵐ[domainMeasure (ball c r)]
      fun x => S.val x * MatrixExponential.field V ψ t x :=
  SmoothMatrixMultiplier.rightValue_ae c r _ _ S.val

def exponentialGradient (S : Value c r G)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (V : MatrixFiber rank) (ψ : Domain → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (t : ℝ) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  SmoothMatrixMultiplier.productGradient c r (MatrixExponential.field V ψ t)
    ((MatrixExponential.contDiff_field V hψ t).of_le (by simp)) S.val D

theorem exponentialGradient_ae (S : Value c r G)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (V : MatrixFiber rank) (ψ : Domain → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (t : ℝ) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      exponentialGradient S D V ψ hψ t x i = D x i * MatrixExponential.field V ψ t x +
        S.val x * ((t * testDerivative ψ x i) • (V * MatrixExponential.field V ψ t x)) := by
  filter_upwards [SmoothMatrixMultiplier.productGradient_ae c r (MatrixExponential.field V ψ t)
    ((MatrixExponential.contDiff_field V hψ t).of_le (by simp)) S.val D] with x hx
  intro i
  exact (hx i).trans (congrArg (fun z => D x i * MatrixExponential.field V ψ t x + S.val x * z)
    (MatrixExponential.coordinateGradient_field V (hψ.of_le (by simp)) t x i))

/-- The varied derivative is proved from the original actual weak
derivative, with no assumed weak chain or product rule. -/
theorem weakGradient_exponential (hr : 0 < r) (S : Value c r G)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S.val D)
    (V : MatrixFiber rank) (hV : ExponentialDirection G V)
    (ψ : Domain → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (t : ℝ) :
    WeakGradient (ball c r) (exponentialValue hMul S V hV ψ hψ t).val
      (exponentialGradient S D V ψ hψ t) :=
  SmoothMatrixMultiplier.weakGradient_product c hr _ (MatrixExponential.contDiff_field V hψ t) _ _ hw

def directionGradient (c : Domain) (r : ℝ) (ψ : Domain → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (V : MatrixFiber rank) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  SmoothBallMultiplier.derivativeTerm c r ψ hψ (Lp.const 2 (domainMeasure (ball c r)) V)

theorem directionGradient_ae (ψ : Domain → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (V : MatrixFiber rank) : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      directionGradient c r ψ hψ V x i = testDerivative ψ x i • V := by
  filter_upwards [SmoothBallMultiplier.derivativeTerm_ae c r ψ hψ
    (Lp.const 2 (domainMeasure (ball c r)) V),
    Lp.coeFn_const 2 (domainMeasure (ball c r)) V] with x hx hy
  intro i
  change SmoothBallMultiplier.derivativeTerm c r ψ hψ _ x i = _
  rw [hx, hy]
  rfl

variable (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1)

/-- The energy comparison is exactly quadratic in t after orthogonal
transport. The identity holds even before imposing stationarity. -/
theorem norm_residual_exponential
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (S : Value c r G) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (V : MatrixFiber rank) (hV : ExponentialDirection G V)
    (ψ : Domain → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (t : ℝ) :
    ‖residual horth A (exponentialValue hMul S V hV ψ hψ t) (exponentialGradient S D V ψ hψ t)‖ =
      ‖transformed horth A S D + t • directionGradient c r ψ (hψ.of_le (by simp)) V‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  let a := transformed horth A S D
  let B := directionGradient c r ψ (hψ.of_le (by simp)) V
  filter_upwards [residual_ae horth A (exponentialValue hMul S V hV ψ hψ t)
      (exponentialGradient S D V ψ hψ t),
    exponentialValue_ae hMul S V hV ψ hψ t, exponentialGradient_ae S D V ψ hψ t,
    gauge_equation horth A S D, Lp.coeFn_add a (t • B), Lp.coeFn_smul t B,
    directionGradient_ae (c := c) (r := r) ψ (hψ.of_le (by simp)) V,
    orthogonal horth S] with x hR hS hD hg hs ht hB ho
  change ∀ i, B x i = testDerivative ψ x i • V at hB
  change ∀ i, D x i = S.val x * a x i - A x i*S.val x at hg
  have he : residual horth A (exponentialValue hMul S V hV ψ hψ t)
        (exponentialGradient S D V ψ hψ t) x =
      GaugeForcing.action (MatrixFiber.transpose (S.val x)) (MatrixExponential.field V ψ t x)
        ((a + t • B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) x) := by
    rw [hR, hs]
    ext i
    simp only [PiLp.toLp_apply, GaugeForcing.action_apply, MatrixFiber.transpose_transpose]
    rw [hD i, hS, hg i]
    change _ = S.val x * (a x i + (t • B :
      Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) x i) * MatrixExponential.field V ψ t x
    rw [ht]
    change _ = S.val x * (a x i + t • B x i) * MatrixExponential.field V ψ t x
    rw [hB i]
    simp only [mul_smul_comm, smul_smul]
    noncomm_ring
  rw [he]
  exact GaugeForcing.norm_action _ _ _
    (GaugeGradientBound.transpose_orthogonal _ ho) (horth _ (hV (t * ψ x)))

end
end YangMillsUniqueness.Gauge.VariationalGauge
