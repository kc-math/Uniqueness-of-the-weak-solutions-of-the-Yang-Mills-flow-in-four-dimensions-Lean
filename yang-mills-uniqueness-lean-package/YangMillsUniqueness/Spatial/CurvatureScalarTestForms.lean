import YangMillsUniqueness.Spatial.WeakGradientL1
import YangMillsUniqueness.Spatial.WeakCurl

/-! Actual bounded linear and bilinear scalar-test maps on the spatial
L2 classes. A fixed bounded test makes the tested curvature polynomial
continuous on L2, so its time rule can use the genuine connection
primitive without assuming a time derivative of curvature. -/

namespace YangMillsUniqueness.Spatial.CurvatureScalarTestForms
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (b : Domain) (r : ℝ)
local notation "μ" => domainMeasure (ball b r)

def coefficient (i : Fin 4) : Lp (CoefficientFiber rank) 2 μ →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
  WeakSobolevClosed.coefficientProjection (ball b r) i

theorem coefficient_ae (i : Fin 4) (A : Lp (CoefficientFiber rank) 2 μ) :
    coefficient b r i A =ᵐ[μ] fun x => A x i := WeakSobolevClosed.coefficientProjection_ae _ _ _

def tensorCoefficient (i j : Fin 4) : Lp (TensorFiber rank) 2 μ →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
  (coefficient b r j).comp ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL 2 μ)

theorem tensorCoefficient_ae (i j : Fin 4) (F : Lp (TensorFiber rank) 2 μ) :
    tensorCoefficient b r i j F =ᵐ[μ] fun x => F x i j := by
  filter_upwards [coefficient_ae b r j ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL 2 μ F),
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).coeFn_compLpL F] with x hj hi
  exact hj.trans (congrArg (fun a : CoefficientFiber rank => a j) hi)

variable (φ : Domain → ℝ) (hφ : Continuous φ)

include hφ in
theorem scalar_memLp_two : MemLp φ 2 μ :=
  (SmoothBallMultiplier.memLp_top_ball_of_continuous b r hφ).mono_exponent (by norm_num : (2 : ℝ≥0∞)≤(∞ : ℝ≥0∞))

def average : Lp (MatrixFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ 2 2 ((scalar_memLp_two b r φ hφ).toLp φ)

include hφ in
theorem average_integrable (A : Lp (MatrixFiber rank) 2 μ) : Integrable (fun x => φ x • A x) μ :=
  memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1
    (scalar_memLp_two b r φ hφ) (Lp.memLp A))

theorem average_apply (A : Lp (MatrixFiber rank) 2 μ) :
    average b r φ hφ A=∫ x,φ x • A x ∂μ := by
  rw [average,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(scalar_memLp_two b r φ hφ).coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.lsmul_apply,hx]

def matrixBracket : Lp (MatrixFiber rank) 2 μ →L[ℝ] Lp (MatrixFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  let B : Lp (MatrixFiber rank) 2 μ →L[ℝ] Lp (MatrixFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
    (Reuse.realCommutator (V := MatrixFiber rank)).lpPairing μ 2 2
  B.bilinearComp (SmoothBallMultiplier.multiply b r φ hφ) (ContinuousLinearMap.id ℝ _)

include hφ in
theorem matrixBracket_integrable (A B : Lp (MatrixFiber rank) 2 μ) :
    Integrable (fun x => φ x • ⁅A x,B x⁆) μ := by
  have hi : Integrable (fun x => (Reuse.realCommutator (V := MatrixFiber rank)) (SmoothBallMultiplier.multiply b r φ hφ A x) (B x)) μ :=
    memLp_one_iff_integrable.mp ((Reuse.realCommutator (V := MatrixFiber rank)).memLp_of_bilin 1
      (Lp.memLp (SmoothBallMultiplier.multiply b r φ hφ A)) (Lp.memLp B))
  apply hi.congr
  filter_upwards [SmoothBallMultiplier.multiply_ae b r φ hφ A] with x hx
  rw [hx,map_smul,smul_apply,Reuse.realCommutator_apply]

theorem matrixBracket_apply (A B : Lp (MatrixFiber rank) 2 μ) :
    matrixBracket b r φ hφ A B=∫ x,φ x • ⁅A x,B x⁆ ∂μ := by
  change ((Reuse.realCommutator (V := MatrixFiber rank)).lpPairing μ 2 2) (SmoothBallMultiplier.multiply b r φ hφ A) B=_
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [SmoothBallMultiplier.multiply_ae b r φ hφ A] with x hx
  rw [hx,map_smul,smul_apply,Reuse.realCommutator_apply]

def oneTest (i : Fin 4) : Lp (CoefficientFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  (average b r φ hφ).comp (coefficient b r i)

def curvatureTest (i j : Fin 4) : Lp (TensorFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  (average b r φ hφ).comp (tensorCoefficient b r i j)

def quadratic (i j : Fin 4) : Lp (CoefficientFiber rank) 2 μ →L[ℝ]
    Lp (CoefficientFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  (matrixBracket b r φ hφ).bilinearComp (coefficient b r i) (coefficient b r j)

include hφ in
theorem oneTest_integrable (i : Fin 4) (A : Lp (CoefficientFiber rank) 2 μ) :
    Integrable (fun x => φ x • A x i) μ :=
  (average_integrable b r φ hφ (coefficient b r i A)).congr
    ((coefficient_ae b r i A).mono (fun x hx => congrArg (φ x • ·) hx))

theorem oneTest_apply (i : Fin 4) (A : Lp (CoefficientFiber rank) 2 μ) :
    oneTest b r φ hφ i A=∫ x,φ x • A x i ∂μ := by
  rw [oneTest,ContinuousLinearMap.comp_apply,average_apply]
  exact integral_congr_ae ((coefficient_ae b r i A).mono (fun x hx => congrArg (φ x • ·) hx))

include hφ in
theorem curvatureTest_integrable (i j : Fin 4) (F : Lp (TensorFiber rank) 2 μ) :
    Integrable (fun x => φ x • F x i j) μ :=
  (average_integrable b r φ hφ (tensorCoefficient b r i j F)).congr
    ((tensorCoefficient_ae b r i j F).mono (fun x hx => congrArg (φ x • ·) hx))

theorem curvatureTest_apply (i j : Fin 4) (F : Lp (TensorFiber rank) 2 μ) :
    curvatureTest b r φ hφ i j F=∫ x,φ x • F x i j ∂μ := by
  rw [curvatureTest,ContinuousLinearMap.comp_apply,average_apply]
  exact integral_congr_ae ((tensorCoefficient_ae b r i j F).mono (fun x hx => congrArg (φ x • ·) hx))

include hφ in
theorem quadratic_integrable (i j : Fin 4) (A B : Lp (CoefficientFiber rank) 2 μ) :
    Integrable (fun x => φ x • ⁅A x i,B x j⁆) μ := by
  apply (matrixBracket_integrable b r φ hφ (coefficient b r i A) (coefficient b r j B)).congr
  filter_upwards [coefficient_ae b r i A,coefficient_ae b r j B] with x ha hb
  rw [ha,hb]

theorem quadratic_apply (i j : Fin 4) (A B : Lp (CoefficientFiber rank) 2 μ) :
    quadratic b r φ hφ i j A B=∫ x,φ x • ⁅A x i,B x j⁆ ∂μ := by
  change matrixBracket b r φ hφ (coefficient b r i A) (coefficient b r j B)=_
  rw [matrixBracket_apply]
  apply integral_congr_ae
  filter_upwards [coefficient_ae b r i A,coefficient_ae b r j B] with x ha hb
  rw [ha,hb]

end
end YangMillsUniqueness.Spatial.CurvatureScalarTestForms
