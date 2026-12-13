import YangMillsUniqueness.Spatial.WeakCurvatureTestPolynomial
import YangMillsUniqueness.Analysis.BilinearLimit

/-! The actual cyclic Bianchi test residual is a continuous expression
in the spatial L2 connection and curvature. Each commutator integral is
a bounded bilinear form; each tested curvature derivative is a bounded
linear form. Strong L2 limits can therefore pass the genuine identity. -/

namespace YangMillsUniqueness.Spatial.CurvatureBianchiTestForms
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment HilbertCurvature CurvatureScalarTestForms
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ) (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
local notation "μ" => domainMeasure (ball b r)

theorem continuous_bilinear {X Y Z J : Type*} [TopologicalSpace J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →L[ℝ] Y →L[ℝ] Z)
    {a : J → X} {F : J → Y} (ha : Continuous a) (hF : Continuous F) :
    Continuous (fun t => B (a t) (F t)) := B.continuous₂.comp (ha.prodMk hF)

def commutatorTest (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ →L[ℝ]
    Lp (TensorFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  (matrixBracket b r φ hφ.continuous).bilinearComp (coefficient b r i) (tensorCoefficient b r j k)

include hφ in
theorem commutatorTest_integrable (i j k : Fin 4) (a : Lp (CoefficientFiber rank) 2 μ)
    (F : Lp (TensorFiber rank) 2 μ) : Integrable (fun x => φ x • ⁅a x i,F x j k⁆) μ := by
  apply (matrixBracket_integrable b r φ hφ.continuous (coefficient b r i a) (tensorCoefficient b r j k F)).congr
  filter_upwards [coefficient_ae b r i a,tensorCoefficient_ae b r j k F] with x ha hF
  rw [ha,hF]

theorem commutatorTest_apply (i j k : Fin 4) (a : Lp (CoefficientFiber rank) 2 μ)
    (F : Lp (TensorFiber rank) 2 μ) : commutatorTest b r φ hφ i j k a F=∫ x,φ x • ⁅a x i,F x j k⁆ ∂μ := by
  change matrixBracket b r φ hφ.continuous (coefficient b r i a) (tensorCoefficient b r j k F)=_
  rw [matrixBracket_apply]
  apply integral_congr_ae
  filter_upwards [coefficient_ae b r i a,tensorCoefficient_ae b r j k F] with x ha hF
  rw [ha,hF]

def linear (i j k : Fin 4) : Lp (TensorFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  curvatureTest b r (fun x => testDerivative φ x i) (WeakCurvatureTestPolynomial.derivative_continuous φ hφ i) j k+
  curvatureTest b r (fun x => testDerivative φ x j) (WeakCurvatureTestPolynomial.derivative_continuous φ hφ j) k i+
  curvatureTest b r (fun x => testDerivative φ x k) (WeakCurvatureTestPolynomial.derivative_continuous φ hφ k) i j

def nonlinear (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ →L[ℝ]
    Lp (TensorFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  commutatorTest b r φ hφ i j k+commutatorTest b r φ hφ j k i+commutatorTest b r φ hφ k i j

theorem linear_apply (i j k : Fin 4) (F : Lp (TensorFiber rank) 2 μ) : linear b r φ hφ i j k F=
    (∫ x,testDerivative φ x i • F x j k ∂μ)+(∫ x,testDerivative φ x j • F x k i ∂μ)+
      (∫ x,testDerivative φ x k • F x i j ∂μ) := by
  simp only [linear,add_apply,curvatureTest_apply]

theorem nonlinear_apply (i j k : Fin 4) (a : Lp (CoefficientFiber rank) 2 μ) (F : Lp (TensorFiber rank) 2 μ) :
    nonlinear b r φ hφ i j k a F=(∫ x,φ x • ⁅a x i,F x j k⁆ ∂μ)+
      (∫ x,φ x • ⁅a x j,F x k i⁆ ∂μ)+(∫ x,φ x • ⁅a x k,F x i j⁆ ∂μ) := by
  simp only [nonlinear,add_apply,commutatorTest_apply]

def residual (i j k : Fin 4) (a : Lp (CoefficientFiber rank) 2 μ) (F : Lp (TensorFiber rank) 2 μ) : MatrixFiber rank :=
  linear b r φ hφ i j k F-nonlinear b r φ hφ i j k a F

theorem residual_apply (i j k : Fin 4) (a : Lp (CoefficientFiber rank) 2 μ) (F : Lp (TensorFiber rank) 2 μ) :
    residual b r φ hφ i j k a F=
      ((∫ x,testDerivative φ x i • F x j k ∂μ)+(∫ x,testDerivative φ x j • F x k i ∂μ)+
        (∫ x,testDerivative φ x k • F x i j ∂μ))-
      ((∫ x,φ x • ⁅a x i,F x j k⁆ ∂μ)+(∫ x,φ x • ⁅a x j,F x k i⁆ ∂μ)+
        (∫ x,φ x • ⁅a x k,F x i j⁆ ∂μ)) := by
  rw [residual,linear_apply,nonlinear_apply]

theorem continuous_residual (i j k : Fin 4) : Continuous (fun z :
    Lp (CoefficientFiber rank) 2 μ × Lp (TensorFiber rank) 2 μ => residual b r φ hφ i j k z.1 z.2) := by
  let L : Lp (TensorFiber rank) 2 μ →L[ℝ] MatrixFiber rank := linear b r φ hφ i j k
  let B : Lp (CoefficientFiber rank) 2 μ →L[ℝ] Lp (TensorFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
    nonlinear b r φ hφ i j k
  exact (L.continuous.comp continuous_snd).sub B.continuous₂

theorem tendsto_residual {J : Type*} {l : Filter J} (i j k : Fin 4)
    {a : J → Lp (CoefficientFiber rank) 2 μ} {F : J → Lp (TensorFiber rank) 2 μ}
    {a₀ : Lp (CoefficientFiber rank) 2 μ} {F₀ : Lp (TensorFiber rank) 2 μ}
    (ha : Tendsto a l (𝓝 a₀)) (hF : Tendsto F l (𝓝 F₀)) :
    Tendsto (fun n => residual b r φ hφ i j k (a n) (F n)) l (𝓝 (residual b r φ hφ i j k a₀ F₀)) := by
  let L : Lp (TensorFiber rank) 2 μ →L[ℝ] MatrixFiber rank := linear b r φ hφ i j k
  let B : Lp (CoefficientFiber rank) 2 μ →L[ℝ] Lp (TensorFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
    nonlinear b r φ hφ i j k
  have hl : Tendsto (fun n => L (F n)) l (𝓝 (L F₀)) := (L.continuous.tendsto F₀).comp hF
  have hb : Tendsto (fun n => B (a n) (F n)) l (𝓝 (B a₀ F₀)) := BilinearLimit.tendsto B ha hF
  exact hl.sub hb

end
end YangMillsUniqueness.Spatial.CurvatureBianchiTestForms
