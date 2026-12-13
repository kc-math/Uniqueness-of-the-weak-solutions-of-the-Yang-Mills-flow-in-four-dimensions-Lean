import YangMillsUniqueness.Spatial.ScalarNeumannMatrixLift
import YangMillsUniqueness.Spatial.ThirdNeumannApproximationSmooth
import YangMillsUniqueness.Analysis.FiniteMeasureThree

/-!
# Actual scalar lower-order L3 Neumann estimates on the unit ball

The genuine smooth scalar field and its gradient are identified with the
same previously constructed energy Neumann inverse via a norm-one
rank-one matrix embedding. Its constructed L4 regularity, faithful finite
measure inclusions, and actual compatibility give quantitative L3 bounds
in terms of the literal scalar Laplacian. No boundary L3 estimate is a
premise.
-/

namespace YangMillsUniqueness.Spatial.ScalarNeumannLowerOrder
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare NeumannSmoothIdentification
open NewtonFundamentalSolutionDistribution ScalarNeumannGluing ScalarNeumannMatrixLift
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

abbrev μ : Measure Domain := domainMeasure (ball (0 : Domain) 1)
local instance : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

def forcingFactor : ℝ := ‖Lp.const 6 μ (1 : ℝ)‖
def valueConstant : ℝ := NeumannValueTwelve.volumeFactor 1*(136*(SmoothBallSobolev.smoothConstant : ℝ))*forcingFactor
def gradientConstant : ℝ := NeumannValueTwelve.volumeFactor 1*(68*(SmoothBallSobolev.smoothConstant : ℝ))*forcingFactor
def constant : ℝ := valueConstant+gradientConstant

theorem forcingFactor_nonneg : 0 ≤ forcingFactor := norm_nonneg _
theorem valueConstant_nonneg : 0 ≤ valueConstant := by
  exact mul_nonneg (mul_nonneg (NeumannValueTwelve.volumeFactor_nonneg 1)
    (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))) forcingFactor_nonneg
theorem gradientConstant_nonneg : 0 ≤ gradientConstant := by
  exact mul_nonneg (mul_nonneg (NeumannValueTwelve.volumeFactor_nonneg 1)
    (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))) forcingFactor_nonneg
theorem constant_nonneg : 0 ≤ constant := add_nonneg valueConstant_nonneg gradientConstant_nonneg

def valueTwo (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Lp (MatrixFiber 1) 2 μ :=
  (SmoothNeumannHessianLp.continuous_memLp_ball 0 1 (smooth_matrix hu).continuous).toLp (matrix u)

def gradientTwo (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Lp (CoefficientFiber 1) 2 μ :=
  (SmoothNeumannHessianLp.continuous_memLp_ball 0 1
    (continuous_coordinateGradient ((smooth_matrix hu).of_le (by simp)))).toLp (coordinateGradient (matrix u))

theorem valueTwo_ae (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : valueTwo u hu =ᵐ[μ] matrix u := MemLp.coeFn_toLp _
theorem gradientTwo_ae (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    gradientTwo u hu =ᵐ[μ] coordinateGradient (matrix u) := MemLp.coeFn_toLp _

def sourceThree (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Lp (MatrixFiber 1) 3 μ :=
  (ThirdNeumannApproximationSmooth.continuous_memLp_three 1
    (smooth_matrix (smooth_laplacian hu).neg).continuous).toLp (matrix (fun x => -laplacian u x))

theorem sourceThree_ae (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    sourceThree u hu =ᵐ[μ] matrix (fun x => -laplacian u x) := MemLp.coeFn_toLp _

def sourceTwo (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Lp (MatrixFiber 1) 2 μ :=
  FiniteMeasureThree.lower μ (sourceThree u hu)

theorem sourceTwo_ae (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    sourceTwo u hu =ᵐ[μ] matrix (fun x => -laplacian u x) :=
  (FiniteMeasureThree.lower_ae μ (sourceThree u hu)).trans (sourceThree_ae u hu)

theorem sourceTwo_laplacian_ae (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    sourceTwo u hu =ᵐ[μ] fun x => -SmoothNeumannHessianEstimate.laplacian (matrix u) x := by
  apply (sourceTwo_ae u hu).trans
  exact Eventually.of_forall fun x => by
    change matrix (fun y => -laplacian u y) x = -SmoothNeumannHessianEstimate.laplacian (matrix u) x
    rw [laplacian_matrix hu x]
    simp only [ScalarNeumannMatrixLift.matrix,neg_smul]

theorem sourceThree_norm (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ‖sourceThree u hu‖ = (eLpNorm (laplacian u) 3 μ).toReal := by
  rw [Lp.norm_def,eLpNorm_congr_ae (sourceThree_ae u hu)]
  congr 1
  exact eLpNorm_congr_norm_ae
    (smooth_matrix (smooth_laplacian hu).neg).continuous.aestronglyMeasurable
    (smooth_laplacian hu).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [norm_matrix,norm_neg])

theorem norm_sourceTwo_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ‖sourceTwo u hu‖ ≤ forcingFactor*(eLpNorm (laplacian u) 3 μ).toReal := by
  simpa only [sourceTwo,forcingFactor,sourceThree_norm] using FiniteMeasureThree.norm_lower_le μ (sourceThree u hu)

theorem sourceTwo_mean (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : NormalZero 1 u) :
    (∫ x, sourceTwo u hu x ∂μ) = 0 := by
  rw [integral_congr_ae (sourceTwo_ae u hu)]
  change (∫ x, (-laplacian u x) • (1 : MatrixFiber 1) ∂μ) = 0
  rw [integral_smul_const,integral_neg]
  change (-(∫ x in ball (0 : Domain) 1, laplacian u x)) • (1 : MatrixFiber 1) = 0
  rw [laplacian_mean_zero hu hν,neg_zero,zero_smul]

def forcing (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : NormalZero 1 u) :
    NeumannHessianOperator.Forcing 1 1 := ⟨sourceTwo u hu,by
  change NeumannBoundaryData.integralL μ (sourceTwo u hu) = 0
  rw [NeumannBoundaryData.integralL_apply,sourceTwo_mean u hu hν]⟩

theorem valueTwo_mean (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) : (∫ x, valueTwo u hu x ∂μ) = 0 := by
  rw [integral_congr_ae (valueTwo_ae u hu)]
  change (∫ x, u x • (1 : MatrixFiber 1) ∂μ) = 0
  rw [integral_smul_const]
  change (∫ x in ball (0 : Domain) 1, u x) • (1 : MatrixFiber 1) = 0
  rw [hm,zero_smul]

theorem valueTwo_eq_base (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    valueTwo u hu = baseValue (by norm_num : (0 : ℝ) < 1) (sourceTwo u hu) :=
  smooth_value_eq_baseValue (by norm_num) (matrix u) (smooth_matrix hu) (normal_matrix hu hν)
    (valueTwo u hu) (sourceTwo u hu) (gradientTwo u hu) (valueTwo_ae u hu) (gradientTwo_ae u hu)
    (sourceTwo_laplacian_ae u hu) (valueTwo_mean u hu hm)

theorem gradientTwo_eq_base (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    gradientTwo u hu = baseGradient (by norm_num : (0 : ℝ) < 1) (sourceTwo u hu) :=
  smooth_gradient_eq_baseGradient (by norm_num) (matrix u) (smooth_matrix hu) (normal_matrix hu hν)
    (valueTwo u hu) (sourceTwo u hu) (gradientTwo u hu) (valueTwo_ae u hu) (gradientTwo_ae u hu)
    (sourceTwo_laplacian_ae u hu) (valueTwo_mean u hu hm)

theorem valueThree_ae (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    NeumannValueTwelve.valueThree (by norm_num : (0 : ℝ) < 1) (forcing u hu hν) =ᵐ[μ] matrix u := by
  have h := NeumannValueTwelve.valueThree_ae (by norm_num : (0 : ℝ) < 1) (forcing u hu hν)
  change _ =ᵐ[μ] baseValue (by norm_num : (0 : ℝ) < 1) (sourceTwo u hu) at h
  rw [← valueTwo_eq_base u hu hν hm] at h
  exact h.trans (valueTwo_ae u hu)

theorem gradientThree_ae (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    NeumannValueTwelve.gradientThree (by norm_num : (0 : ℝ) < 1) (forcing u hu hν) =ᵐ[μ] coordinateGradient (matrix u) := by
  have h := NeumannValueTwelve.gradientThree_ae (by norm_num : (0 : ℝ) < 1) (forcing u hu hν)
  change _ =ᵐ[μ] baseGradient (by norm_num : (0 : ℝ) < 1) (sourceTwo u hu) at h
  rw [← gradientTwo_eq_base u hu hν hm] at h
  exact h.trans (gradientTwo_ae u hu)

theorem norm_valueThree_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : NormalZero 1 u) :
    ‖NeumannValueTwelve.valueThree (by norm_num : (0 : ℝ) < 1) (forcing u hu hν)‖ ≤
      valueConstant*(eLpNorm (laplacian u) 3 μ).toReal := by
  have hb := NeumannValueTwelve.norm_valueThree_le (by norm_num : (0 : ℝ) < 1) (forcing u hu hν)
  have hf : ‖forcing u hu hν‖ ≤ forcingFactor*(eLpNorm (laplacian u) 3 μ).toReal := norm_sourceTwo_le u hu
  calc
    _ ≤ NeumannValueTwelve.volumeFactor 1*(136*1*(SmoothBallSobolev.smoothConstant : ℝ)*‖forcing u hu hν‖) := hb
    _ ≤ NeumannValueTwelve.volumeFactor 1*(136*1*(SmoothBallSobolev.smoothConstant : ℝ)*
        (forcingFactor*(eLpNorm (laplacian u) 3 μ).toReal)) := by
      gcongr
      · exact NeumannValueTwelve.volumeFactor_nonneg 1
    _ = _ := by unfold valueConstant; ring

theorem norm_gradientThree_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : NormalZero 1 u) :
    ‖NeumannValueTwelve.gradientThree (by norm_num : (0 : ℝ) < 1) (forcing u hu hν)‖ ≤
      gradientConstant*(eLpNorm (laplacian u) 3 μ).toReal := by
  have hb := NeumannValueTwelve.norm_gradientThree_le (by norm_num : (0 : ℝ) < 1) (forcing u hu hν)
  have hf : ‖forcing u hu hν‖ ≤ forcingFactor*(eLpNorm (laplacian u) 3 μ).toReal := norm_sourceTwo_le u hu
  calc
    _ ≤ NeumannValueTwelve.volumeFactor 1*(68*(SmoothBallSobolev.smoothConstant : ℝ)*‖forcing u hu hν‖) := hb
    _ ≤ NeumannValueTwelve.volumeFactor 1*(68*(SmoothBallSobolev.smoothConstant : ℝ)*
        (forcingFactor*(eLpNorm (laplacian u) 3 μ).toReal)) := by
      gcongr
      · exact NeumannValueTwelve.volumeFactor_nonneg 1
    _ = _ := by unfold gradientConstant; ring

theorem eLpNorm_eq_norm_of_ae_norm {V : Type*} [NormedAddCommGroup V]
    (q : Lp V 3 μ) (f : Domain → ℝ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖q x‖ = ‖f x‖) :
    eLpNorm f 3 μ = ENNReal.ofReal ‖q‖ := by
  rw [ofReal_norm,Lp.enorm_def]
  exact (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable q) hf h).symm

theorem value_eLpNorm_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    eLpNorm u 3 μ ≤ ENNReal.ofReal valueConstant*eLpNorm (laplacian u) 3 μ := by
  have hi : eLpNorm (laplacian u) 3 μ ≠ ⊤ :=
    (ThirdNeumannApproximationSmooth.continuous_memLp_three 1 (smooth_laplacian hu).continuous).eLpNorm_ne_top
  have he := eLpNorm_eq_norm_of_ae_norm
    (NeumannValueTwelve.valueThree (by norm_num : (0 : ℝ) < 1) (forcing u hu hν)) u hu.continuous.aestronglyMeasurable
    ((valueThree_ae u hu hν hm).mono fun x hx => by rw [hx,norm_matrix])
  rw [he]
  exact (ENNReal.ofReal_le_ofReal (norm_valueThree_le u hu hν)).trans_eq (by
    rw [ENNReal.ofReal_mul valueConstant_nonneg,ENNReal.ofReal_toReal hi])

private theorem continuous_scalarGradient {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Continuous (ScalarNeumannMatrixLift.gradient u) := by
  unfold ScalarNeumannMatrixLift.gradient
  simpa only [Function.comp_def] using
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i : Fin 4 => (smooth_derivative hu i).continuous)

theorem gradient_eLpNorm_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    eLpNorm (ScalarNeumannMatrixLift.gradient u) 3 μ ≤
      ENNReal.ofReal gradientConstant*eLpNorm (laplacian u) 3 μ := by
  have hi : eLpNorm (laplacian u) 3 μ ≠ ⊤ :=
    (ThirdNeumannApproximationSmooth.continuous_memLp_three 1 (smooth_laplacian hu).continuous).eLpNorm_ne_top
  have he : eLpNorm (ScalarNeumannMatrixLift.gradient u) 3 μ =
      ENNReal.ofReal ‖NeumannValueTwelve.gradientThree (by norm_num : (0 : ℝ) < 1) (forcing u hu hν)‖ := by
    rw [ofReal_norm,Lp.enorm_def]
    exact (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (continuous_scalarGradient hu).aestronglyMeasurable ((gradientThree_ae u hu hν hm).mono fun x hx => by
      rw [hx,norm_coordinateGradient_matrix hu x])).symm
  rw [he]
  exact (ENNReal.ofReal_le_ofReal (norm_gradientThree_le u hu hν)).trans_eq (by
    rw [ENNReal.ofReal_mul gradientConstant_nonneg,ENNReal.ofReal_toReal hi])

theorem lower_order_eLpNorm_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    eLpNorm u 3 μ+eLpNorm (ScalarNeumannMatrixLift.gradient u) 3 μ ≤
      ENNReal.ofReal constant*eLpNorm (laplacian u) 3 μ := by
  exact (add_le_add (value_eLpNorm_le u hu hν hm) (gradient_eLpNorm_le u hu hν hm)).trans_eq (by
    rw [← add_mul,constant,ENNReal.ofReal_add valueConstant_nonneg gradientConstant_nonneg])

theorem inner_gradient_eq_fderiv (u : Domain → ℝ) (x : Domain) :
    innerSL ℝ (ScalarNeumannMatrixLift.gradient u x) = fderiv ℝ u x := by
  apply ContinuousLinearMap.ext
  intro v
  have hs : (∑ i : Fin 4, v i • EuclideanSpace.single i 1) = v := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hL := congrArg (fderiv ℝ u x) hs
  have hR := congrArg (innerSL ℝ (ScalarNeumannMatrixLift.gradient u x)) hs
  simp only [map_sum,map_smul] at hL hR
  calc
    _ = ∑ i : Fin 4, v i • innerSL ℝ (ScalarNeumannMatrixLift.gradient u x) (EuclideanSpace.single i 1) := hR.symm
    _ = ∑ i : Fin 4, v i • fderiv ℝ u x (EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simp only [innerSL_apply_apply,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial,
        ScalarNeumannMatrixLift.gradient,PiLp.toLp_apply,derivative,testDerivative]
    _ = _ := hL

theorem norm_fderiv_eq_gradient (u : Domain → ℝ) (x : Domain) :
    ‖fderiv ℝ u x‖ = ‖ScalarNeumannMatrixLift.gradient u x‖ := by
  rw [← inner_gradient_eq_fderiv u x,innerSL_apply_norm]

theorem fderiv_eLpNorm_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    eLpNorm (fderiv ℝ u) 3 μ ≤ ENNReal.ofReal gradientConstant*eLpNorm (laplacian u) 3 μ := by
  have he : eLpNorm (fderiv ℝ u) 3 μ = eLpNorm (ScalarNeumannMatrixLift.gradient u) 3 μ :=
    eLpNorm_congr_norm_ae (hu.continuous_fderiv (by simp)).aestronglyMeasurable
      (continuous_scalarGradient hu).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_fderiv_eq_gradient u x)
  rw [he]
  exact gradient_eLpNorm_le u hu hν hm

theorem lower_order_fderiv_eLpNorm_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : NormalZero 1 u) (hm : (∫ x in ball (0 : Domain) 1, u x) = 0) :
    eLpNorm u 3 μ+eLpNorm (fderiv ℝ u) 3 μ ≤ ENNReal.ofReal constant*eLpNorm (laplacian u) 3 μ := by
  exact (add_le_add (value_eLpNorm_le u hu hν hm) (fderiv_eLpNorm_le u hu hν hm)).trans_eq (by
    rw [← add_mul,constant,ENNReal.ofReal_add valueConstant_nonneg gradientConstant_nonneg])

end
end YangMillsUniqueness.Spatial.ScalarNeumannLowerOrder
