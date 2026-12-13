import YangMillsUniqueness.Spatial.WeakBallTrace
import YangMillsUniqueness.Spatial.WeakCutoff

/-!
# Smooth multiplication on the actual weak Sobolev graph of a ball

The multiplication maps are actual continuous linear maps on L2. Their
bounds follow from continuity on the closed ball. Smooth graph density
proves the full product rule and compatibility with the canonical trace.
-/

namespace YangMillsUniqueness.Spatial.SmoothBallMultiplier

noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCutoff
open WeakCoulombAlignment BallPoincare WeakBallTrace
open Geometry.BallTraceEstimate
open scoped Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance ballFinite (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem memLp_top_ball_of_continuous {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) {f : Domain → V} (hf : Continuous f) :
    MemLp f ∞ (domainMeasure (ball c r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) ∞).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

/-- Actual multiplication by a continuous scalar field on a ball. -/
def multiply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : Continuous χ) :
    Lp V 2 (domainMeasure (ball c r)) →L[ℝ] Lp V 2 (domainMeasure (ball c r)) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (domainMeasure (ball c r)) ∞ 2 2
    ((memLp_top_ball_of_continuous c r hχ).toLp χ)

theorem multiply_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : Continuous χ)
    (q : Lp V 2 (domainMeasure (ball c r))) :
    multiply c r χ hχ q =ᵐ[domainMeasure (ball c r)] fun x => χ x • q x := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder (r := 2)
    ((memLp_top_ball_of_continuous c r hχ).toLp χ) q
  change multiply c r χ hχ q =ᵐ[domainMeasure (ball c r)] _ at h
  filter_upwards [h, (memLp_top_ball_of_continuous c r hχ).coeFn_toLp] with x hx hy
  simpa only [ContinuousLinearMap.lsmul_apply, hy] using hx

private def tensorLinear : Domain →ₗ[ℝ] MatrixFiber rank →ₗ[ℝ] CoefficientFiber rank :=
  LinearMap.mk₂ ℝ tensor
    (by intro a b q; ext i; simp [tensor, add_smul])
    (by intro s a q; ext i; simp [tensor, smul_smul])
    (by intro a q v; ext i; simp [tensor, smul_add])
    (by intro s a q; ext i; simp [tensor, smul_comm s])

def tensorBilin : Domain →L[ℝ] MatrixFiber rank →L[ℝ] CoefficientFiber rank :=
  tensorLinear.mkContinuous₂ 1 (fun a q => by
    change ‖tensor a q‖ ≤ 1 * ‖a‖ * ‖q‖
    simpa only [one_mul] using (norm_tensor a q).le)

/-- The differentiated-weight term, as a bounded map on values. -/
def derivativeTerm (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : ContDiff ℝ 1 χ) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
      Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  tensorBilin.holderL (domainMeasure (ball c r)) ∞ 2 2
    ((memLp_top_ball_of_continuous c r (continuous_scalarGradient hχ)).toLp (scalarGradient χ))

theorem derivativeTerm_ae (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : ContDiff ℝ 1 χ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    derivativeTerm c r χ hχ q =ᵐ[domainMeasure (ball c r)] fun x => tensor (scalarGradient χ x) (q x) := by
  have h := (tensorBilin (rank := rank)).coeFn_holder (r := 2)
    ((memLp_top_ball_of_continuous c r (continuous_scalarGradient hχ)).toLp (scalarGradient χ)) q
  change derivativeTerm c r χ hχ q =ᵐ[domainMeasure (ball c r)] _ at h
  filter_upwards [h, (memLp_top_ball_of_continuous c r (continuous_scalarGradient hχ)).coeFn_toLp]
    with x hx hy
  simpa only [hy, tensorBilin, LinearMap.mkContinuous₂_apply, tensorLinear, LinearMap.mk₂_apply] using hx

/-- The full product-rule gradient, retaining the weight derivative. -/
def productGradient (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : ContDiff ℝ 1 χ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  derivativeTerm c r χ hχ q + multiply c r χ hχ.continuous D

theorem productGradient_ae (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : ContDiff ℝ 1 χ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    productGradient c r χ hχ q D =ᵐ[domainMeasure (ball c r)] cutoffGradient χ q D := by
  filter_upwards [Lp.coeFn_add (derivativeTerm c r χ hχ q) (multiply c r χ hχ.continuous D),
    derivativeTerm_ae c r χ hχ q, multiply_ae c r χ hχ.continuous D] with x hx hy hz
  simp only [productGradient, hx, Pi.add_apply, hy, hz, cutoffGradient_eq]

theorem coordinateGradient_smul (χ : Domain → ℝ) (hχ : ContDiff ℝ 1 χ)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) (x : Domain) :
    coordinateGradient (fun y => χ y • f y) x = cutoffGradient χ f (coordinateGradient f) x := by
  apply PiLp.ext
  intro i
  rw [SmoothWeakGradient.coordinateGradient_apply, cutoffGradient_apply,
    SmoothWeakGradient.coordinateGradient_apply,
    fderiv_fun_smul (hχ.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, testDerivative]
  exact add_comm _ _

/-- Multiplication transports every genuine smooth graph approximation
to a smooth graph approximation of the full product-rule pair. -/
def multiplyApproximation (c : Domain) (r : ℝ) (χ : Domain → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    (A : SmoothApproximation c r q D) :
    SmoothApproximation c r (multiply c r χ hχ.continuous q)
      (productGradient c r χ (hχ.of_le (by simp)) q D) where
  field n x := χ x • A.field n x
  value n := multiply c r χ hχ.continuous (A.value n)
  gradient n := productGradient c r χ (hχ.of_le (by simp)) (A.value n) (A.gradient n)
  smooth n := hχ.smul (A.smooth n)
  value_ae n := by
    filter_upwards [multiply_ae c r χ hχ.continuous (A.value n), A.value_ae n] with x hx hy
    rw [hx, hy]
  gradient_ae n := by
    filter_upwards [productGradient_ae c r χ (hχ.of_le (by simp)) (A.value n) (A.gradient n),
      A.value_ae n, A.gradient_ae n] with x hx hy hz
    rw [hx, coordinateGradient_smul χ (hχ.of_le (by simp)) (A.field n) ((A.smooth n).of_le (by simp))]
    ext i
    simp only [cutoffGradient_apply, hy, hz]
  value_tendsto := (multiply c r χ hχ.continuous).continuous.tendsto _ |>.comp A.value_tendsto
  gradient_tendsto :=
    ((derivativeTerm c r χ (hχ.of_le (by simp))).continuous.tendsto _ |>.comp A.value_tendsto).add
      ((multiply c r χ hχ.continuous).continuous.tendsto _ |>.comp A.gradient_tendsto)

/-- The weak product rule holds for every actual weak pair on the ball. -/
theorem weakGradient_product (c : Domain) {r : ℝ} (hr : 0 < r)
    (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    WeakGradient (ball c r) (multiply c r χ hχ.continuous q)
      (productGradient c r χ (hχ.of_le (by simp)) q D) := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hw
  let B := multiplyApproximation c r χ hχ A
  apply WeakSobolevClosed.weakGradient_of_L2_tendsto (ball c r) B.value B.gradient _
    B.value_tendsto B.gradient_tendsto
  intro n
  exact SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient ((B.smooth n).of_le (by simp)) _)
    (B.value_ae n).symm (B.gradient_ae n).symm

private theorem boundaryWeight_memLp (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : Continuous χ) :
    MemLp (fun θ : UnitSphere => χ (c + r • θ.1)) ∞ sphereMeasure := by
  have hc : Continuous (fun θ : UnitSphere => χ (c + r • θ.1)) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact memLp_top_of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun θ => hC θ (mem_univ _))

/-- Actual boundary multiplication by the restriction of the weight. -/
def boundaryMultiply (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : Continuous χ) :
    BoundaryL2 rank →L[ℝ] BoundaryL2 rank :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL sphereMeasure ∞ 2 2
    ((boundaryWeight_memLp c r χ hχ).toLp (fun θ => χ (c + r • θ.1)))

theorem boundaryMultiply_ae (c : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : Continuous χ)
    (τ : BoundaryL2 rank) : boundaryMultiply c r χ hχ τ =ᵐ[sphereMeasure]
      fun θ => χ (c + r • θ.1) • τ θ := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := MatrixFiber rank)).coeFn_holder (r := 2)
    ((boundaryWeight_memLp c r χ hχ).toLp (fun θ => χ (c + r • θ.1))) τ
  change boundaryMultiply c r χ hχ τ =ᵐ[sphereMeasure] _ at h
  filter_upwards [h, (boundaryWeight_memLp c r χ hχ).coeFn_toLp] with θ hx hy
  simpa only [ContinuousLinearMap.lsmul_apply, hy] using hx

/-- The actual canonical trace obeys the smooth scalar product rule. -/
theorem trace_product (c : Domain) {r : ℝ} (hr : 0 < r)
    (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    trace c hr (multiply c r χ hχ.continuous q) (productGradient c r χ (hχ.of_le (by simp)) q D)
      (weakGradient_product c hr χ hχ q D hw) = boundaryMultiply c r χ hχ.continuous (trace c hr q D hw) := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hw
  let B := multiplyApproximation c r χ hχ A
  have he (n : ℕ) : B.boundary n = boundaryMultiply c r χ hχ.continuous (A.boundary n) := by
    have hb : B.boundary n =ᵐ[sphereMeasure] fun θ => B.field n (c + r • θ.1) :=
      smoothTrace_coe_ae c r (B.field n) ((B.smooth n).of_le (by simp))
    have ha : A.boundary n =ᵐ[sphereMeasure] fun θ => A.field n (c + r • θ.1) :=
      smoothTrace_coe_ae c r (A.field n) ((A.smooth n).of_le (by simp))
    apply Lp.ext
    filter_upwards [hb, ha,
      boundaryMultiply_ae c r χ hχ.continuous (A.boundary n)] with θ hb ha hm
    rw [hb, hm, ha]
    rfl
  have hlim := (boundaryMultiply c r χ hχ.continuous).continuous.tendsto _ |>.comp (trace_isTrace c hr q D hw A)
  exact tendsto_nhds_unique
    (trace_isTrace c hr _ _ (weakGradient_product c hr χ hχ q D hw) B)
    (hlim.congr' (Eventually.of_forall fun n => (he n).symm))

end
end YangMillsUniqueness.Spatial.SmoothBallMultiplier
