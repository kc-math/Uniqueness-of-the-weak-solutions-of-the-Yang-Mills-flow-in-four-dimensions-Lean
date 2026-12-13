import YangMillsUniqueness.Spatial.WeakGradientL1
import YangMillsUniqueness.Spatial.SmoothMatrixMultiplier

/-!
# Products of actual W1,2 matrix fields

L2-by-L2 multiplication produces actual L1 values and gradients.
Strong smooth graph approximation and the proved L1 closedness theorem
give the full distributional matrix product rule. No boundedness or
unjustified L2 product regularity is assumed.
-/

namespace YangMillsUniqueness.Spatial.WeakMatrixProduct

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakBallTrace
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

private theorem tendsto_bilinear {X Y Z ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {l : Filter ι} {u : ι → X} {v : ι → Y} {x : X} {y : Y}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun n => B (u n) (v n)) l (𝓝 (B x y)) :=
  (B.continuous₂.tendsto (x, y)).comp (hu.prodMk_nhds hv)

def leftCoefficients : MatrixFiber rank →L[ℝ] CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  (CoefficientFiber.adjointRightBilin.comp (mapCoefficientsCLM MatrixFiber.transposeL)).flip

@[simp] theorem leftCoefficients_apply (Q : MatrixFiber rank) (D : CoefficientFiber rank)
    (i : Fin 4) : leftCoefficients Q D i = Q * D i := by
  change Q * MatrixFiber.transpose (MatrixFiber.transpose (D i)) = _
  rw [MatrixFiber.transpose_transpose]

def valueProduct
    (q v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (MatrixFiber rank) 1 (domainMeasure (ball c r)) :=
  (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).holderL (domainMeasure (ball c r)) 2 2 1 q v

theorem valueProduct_ae (q v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    valueProduct q v =ᵐ[domainMeasure (ball c r)] fun x => q x * v x :=
  (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).coeFn_holder q v

def gradientProduct (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r)) :=
  SmoothMatrixMultiplier.rightCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 v D +
    leftCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 q E

theorem gradientProduct_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      gradientProduct q D v E x i = D x i * v x + q x * E x i := by
  filter_upwards [Lp.coeFn_add
    (SmoothMatrixMultiplier.rightCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 v D)
    (leftCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 q E),
    (SmoothMatrixMultiplier.rightCoefficients (rank := rank)).coeFn_holder (r := 1) v D,
    (leftCoefficients (rank := rank)).coeFn_holder (r := 1) q E] with x hx hy hz
  change (SmoothMatrixMultiplier.rightCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 v D) x = _ at hy
  change (leftCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 q E) x = _ at hz
  intro i
  change (SmoothMatrixMultiplier.rightCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 v D +
    leftCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 q E :
      Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r))) x i = _
  rw [hx]
  change (SmoothMatrixMultiplier.rightCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 v D) x i +
    (leftCoefficients.holderL (domainMeasure (ball c r)) 2 2 1 q E) x i = _
  rw [hy, hz, SmoothMatrixMultiplier.rightCoefficients_apply, leftCoefficients_apply]

/-- The matrix product has the literal full L1 weak derivative. -/
theorem weakGradient_product (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : WeakGradient (ball c r) q D)
    (v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hv : WeakGradient (ball c r) v E) :
    WeakGradient (ball c r) (valueProduct q v) (gradientProduct q D v E) := by
  obtain ⟨B⟩ := nonempty_smoothApproximation c hr q D hq
  obtain ⟨C⟩ := nonempty_smoothApproximation c hr v E hv
  let w := fun n => valueProduct (B.value n) (C.value n)
  let F := fun n => gradientProduct (B.value n) (B.gradient n) (C.value n) (C.gradient n)
  let M := (ContinuousLinearMap.mul ℝ (MatrixFiber rank)).holderL (domainMeasure (ball c r)) 2 2 1
  let R := (SmoothMatrixMultiplier.rightCoefficients (rank := rank)).holderL (domainMeasure (ball c r)) 2 2 1
  let L := (leftCoefficients (rank := rank)).holderL (domainMeasure (ball c r)) 2 2 1
  have hw : Tendsto w atTop (𝓝 (valueProduct q v)) :=
    tendsto_bilinear M B.value_tendsto C.value_tendsto
  have hF : Tendsto F atTop (𝓝 (gradientProduct q D v E)) :=
    (tendsto_bilinear R C.value_tendsto B.gradient_tendsto).add
      (tendsto_bilinear L B.value_tendsto C.gradient_tendsto)
  apply WeakGradientL1.weakGradient_of_tendsto (Eventually.of_forall ?_) hw hF
  intro n
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => B.field n x * C.field n x) := (B.smooth n).mul (C.smooth n)
  apply SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient (hs.of_le (by simp)) _)
  · filter_upwards [valueProduct_ae (B.value n) (C.value n), B.value_ae n, C.value_ae n] with x hx hy hz
    exact (hx.trans (congrArg₂ (· * ·) hy hz)).symm
  · filter_upwards [gradientProduct_ae (B.value n) (B.gradient n) (C.value n) (C.gradient n),
      B.value_ae n, B.gradient_ae n, C.value_ae n, C.gradient_ae n] with x hx hq hD hv hE
    ext i
    rw [SmoothMatrixMultiplier.coordinateGradient_mul (C.field n) (B.field n)
      ((C.smooth n).of_le (by simp)) ((B.smooth n).of_le (by simp)), hx i, hq, hD, hv, hE]

end
end YangMillsUniqueness.Spatial.WeakMatrixProduct
