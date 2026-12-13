import YangMillsUniqueness.Spatial.WeakCurl
import YangMillsUniqueness.Spatial.WeakMatrixProduct

/-!
# Exterior derivative of q dv for actual W1,2 matrix fields

All products are constructed in L1 from genuine L2 values and gradients.
The second derivatives cancel for the actual smooth approximants. Strong
graph density and distributional L1 closedness pass that cancellation
to every weak pair, without assuming second derivatives of either field.
-/

namespace YangMillsUniqueness.Spatial.WeakExteriorProduct

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallTrace WeakExterior
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def productTensor (D E : CoefficientFiber rank) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => D i * E j))

private def reverseProductTensor (D E : CoefficientFiber rank) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => D j * E i))

def wedgeFiber (D E : CoefficientFiber rank) : HilbertCurvature.TensorFiber rank :=
  productTensor D E - reverseProductTensor D E

@[simp] theorem wedgeFiber_apply (D E : CoefficientFiber rank) (i j : Fin 4) :
    wedgeFiber D E i j = D i * E j - D j * E i := rfl

theorem norm_productTensor_le (D E : CoefficientFiber rank) : ‖productTensor D E‖ ≤ ‖D‖ * ‖E‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he : (‖D‖ * ‖E‖) ^ 2 = ∑ i, ∑ j, (‖D i‖ * ‖E j‖) ^ 2 := by
    simp only [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [he]
  simp only [productTensor, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_mul_le (D i) (E j))

private theorem norm_reverseProductTensor (D E : CoefficientFiber rank) :
    ‖reverseProductTensor D E‖ = ‖productTensor D E‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [reverseProductTensor, productTensor, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  exact Finset.sum_comm

theorem norm_wedgeFiber_le (D E : CoefficientFiber rank) : ‖wedgeFiber D E‖ ≤ 2 * ‖D‖ * ‖E‖ := by
  have h := norm_sub_le (productTensor D E) (reverseProductTensor D E)
  rw [norm_reverseProductTensor] at h
  exact h.trans (by nlinarith [norm_productTensor_le D E])

private def wedgeLinear : CoefficientFiber rank →ₗ[ℝ] CoefficientFiber rank →ₗ[ℝ] HilbertCurvature.TensorFiber rank :=
  LinearMap.mk₂ ℝ wedgeFiber
    (by intro a b d; ext i j; simp only [wedgeFiber_apply, PiLp.add_apply, add_mul]; abel)
    (by intro s a d; ext i j; simp only [wedgeFiber_apply, PiLp.smul_apply, smul_mul_assoc, ← smul_sub])
    (by intro a b d; ext i j; simp only [wedgeFiber_apply, PiLp.add_apply, mul_add]; abel)
    (by intro s a d; ext i j; simp only [wedgeFiber_apply, PiLp.smul_apply, mul_smul_comm, ← smul_sub])

def wedgeBilin : CoefficientFiber rank →L[ℝ] CoefficientFiber rank →L[ℝ] HilbertCurvature.TensorFiber rank :=
  wedgeLinear.mkContinuous₂ 2 norm_wedgeFiber_le

variable {c : Domain} {r : ℝ}

def primitive (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r)) :=
  WeakMatrixProduct.leftCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 q E

theorem primitive_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    primitive q E =ᵐ[domainMeasure (ball c r)] fun x => WeakMatrixProduct.leftCoefficients (q x) (E x) :=
  (WeakMatrixProduct.leftCoefficients (rank := rank)).coeFn_holder (r := 1) q E

def wedge (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure (ball c r)) :=
  wedgeBilin.holderL (domainMeasure (ball c r)) 2 2 1 D E

theorem wedge_ae (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    wedge D E =ᵐ[domainMeasure (ball c r)] fun x => wedgeFiber (D x) (E x) :=
  (wedgeBilin (rank := rank)).coeFn_holder (r := 1) D E

private theorem smooth_weakCurl (U : Set Domain) (q v : Domain → MatrixFiber rank)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    WeakCurl U (fun x => WeakMatrixProduct.leftCoefficients (q x) (coordinateGradient v x))
      (fun x => wedgeFiber (coordinateGradient q x) (coordinateGradient v x)) := by
  let a := fun x => WeakMatrixProduct.leftCoefficients (q x) (coordinateGradient v x)
  let D := fun k => coordinateGradient (fun x => q x * coordinateGradient v x k)
  have hvd (k : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ v x (EuclideanSpace.single k 1)) :=
    (hv.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hd (k : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => coordinateGradient v x k) := by
    simpa only [SmoothWeakGradient.coordinateGradient_apply] using hvd k
  have hgrad (k : Fin 4) : WeakGradient U (fun x => a x k) (D k) :=
    SmoothWeakGradient.weakGradient_coordinateGradient ((hq.mul (hd k)).of_le (by simp)) U
  apply (weakCurl_of_component_gradients a D hgrad).congr (EventuallyEq.refl _ _) ?_
  apply Eventually.of_forall
  intro x
  ext i j
  change coordinateGradient (fun y => q y * coordinateGradient v y j) x i -
    coordinateGradient (fun y => q y * coordinateGradient v y i) x j =
      coordinateGradient q x i * coordinateGradient v x j - coordinateGradient q x j * coordinateGradient v x i
  simp only [SmoothWeakGradient.coordinateGradient_apply]
  rw [CoordinateGauge.Calculus.directional_mul (hq.differentiable (by simp) x)
      ((hvd j).differentiable (by simp) x),
    CoordinateGauge.Calculus.directional_mul (hq.differentiable (by simp) x)
      ((hvd i).differentiable (by simp) x),
    CoordinateGauge.Calculus.directional_commute hv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
  noncomm_ring

private theorem tendsto_bilinear {X Y Z ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {l : Filter ι} {u : ι → X} {v : ι → Y} {x : X} {y : Y}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun n => B (u n) (v n)) l (𝓝 (B x y)) :=
  (B.continuous₂.tendsto (x, y)).comp (hu.prodMk_nhds hv)

/-- The exact weak identity d(q dv) = dq wedge dv, with no second weak
derivative assumption on q or v. -/
theorem weakCurl_primitive (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : WeakGradient (ball c r) q D)
    (v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hv : WeakGradient (ball c r) v E) :
    WeakCurl (ball c r) (primitive q E) (wedge D E) := by
  obtain ⟨B⟩ := nonempty_smoothApproximation c hr q D hq
  obtain ⟨C⟩ := nonempty_smoothApproximation c hr v E hv
  let M := (WeakMatrixProduct.leftCoefficients (rank := rank)).holderL (domainMeasure (ball c r)) 2 2 1
  let W := (wedgeBilin (rank := rank)).holderL (domainMeasure (ball c r)) 2 2 1
  have hp : Tendsto (fun n => primitive (B.value n) (C.gradient n)) atTop (𝓝 (primitive q E)) :=
    tendsto_bilinear M B.value_tendsto C.gradient_tendsto
  have hF : Tendsto (fun n => wedge (B.gradient n) (C.gradient n)) atTop (𝓝 (wedge D E)) :=
    tendsto_bilinear W B.gradient_tendsto C.gradient_tendsto
  apply weakCurl_of_tendsto (Eventually.of_forall ?_) hp hF
  intro n
  apply (smooth_weakCurl (ball c r) (B.field n) (C.field n) (B.smooth n) (C.smooth n)).congr
  · filter_upwards [primitive_ae (B.value n) (C.gradient n), B.value_ae n, C.gradient_ae n] with x hx hq hE
    exact (hx.trans (congrArg₂ (fun u D => WeakMatrixProduct.leftCoefficients u D) hq hE)).symm
  · filter_upwards [wedge_ae (B.gradient n) (C.gradient n), B.gradient_ae n, C.gradient_ae n] with x hx hD hE
    exact (hx.trans (congrArg₂ wedgeFiber hD hE)).symm

end
end YangMillsUniqueness.Spatial.WeakExteriorProduct
