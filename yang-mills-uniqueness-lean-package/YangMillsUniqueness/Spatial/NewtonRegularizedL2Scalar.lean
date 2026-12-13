import YangMillsUniqueness.Spatial.NewtonRegularizedL2Hodge

/-!
# Uniform scalar L2 bounds for regularized Newton Hessian convolution

The scalar convolution is the literal convolution with each regularized
Newton Hessian coefficient. A rank-one matrix embedding and a norm-one
coordinate projection transfer the constructed Hodge estimate to it.
The constant 4 pi squared is independent of the regularization scale.
-/

namespace YangMillsUniqueness.Spatial.NewtonRegularizedL2Scalar
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakDerivativeConvolution
open NewtonFundamentalSolutionRegularization NewtonRegularizedL2Jets
open NewtonRegularizedL2Hodge
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {ε : ℝ}

theorem norm_unit : ‖(1 : MatrixFiber 1)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [MatrixFiber.norm_sq_eq_sum]
  simp

def project (j : Fin 4) : CoefficientFiber 1 →L[ℝ] ℝ :=
  (innerSL ℝ (1 : MatrixFiber 1)).comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber 1) j)

@[simp] theorem project_apply (j : Fin 4) (D : CoefficientFiber 1) :
    project j D = inner ℝ (1 : MatrixFiber 1) (D j) := rfl

theorem norm_project_le (j : Fin 4) : ‖project j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro D
  simp only [project_apply, one_mul]
  exact (norm_inner_le_norm (1 : MatrixFiber 1) (D j)).trans (by
    simpa only [norm_unit,one_mul] using PiLp.norm_apply_le D j)

theorem norm_forcing (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ‖NewtonRegularizedL2Convolution.forcingL2 (forcing f (1 : MatrixFiber 1))
      (smooth_forcing f hf 1) (compact_forcing f hs 1)‖ =
      ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [NewtonRegularizedL2Convolution.class_norm_sq _ _
    (NewtonRegularizedL2Convolution.forcingL2_ae _ _ _),
    NewtonRegularizedL2Convolution.class_norm_sq _ _
    (NewtonRegularizedL2Convolution.forcingL2_ae _ _ _)]
  simp only [NewtonRegularizedL2Hodge.forcing,norm_smul,norm_unit,mul_one]

def convolution (ε : ℝ) (i j : Fin 4) (f : Domain → ℝ) : Domain → ℝ :=
  NewtonFundamentalSolutionRegularization.hessian ε i j ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f

theorem project_hessian (f : Domain → ℝ) (x : Domain) (i j : Fin 4) :
    inner ℝ (1 : MatrixFiber 1) (smooth f (hessianKernel ε (1 : MatrixFiber 1) i j) x) =
      convolution ε i j f x := by
  rw [smooth_apply]
  simp only [hessianKernel,smul_smul]
  change inner ℝ (1 : MatrixFiber 1) (∫ y, (f (x-y) * NewtonFundamentalSolutionRegularization.hessian ε i j y) • (1 : MatrixFiber 1)) = _
  rw [integral_smul_const, inner_smul_right,real_inner_self_eq_norm_sq,norm_unit]
  simp only [one_pow,mul_one]
  change (∫ y, f (x-y) * NewtonFundamentalSolutionRegularization.hessian ε i j y) =
    ∫ y, NewtonFundamentalSolutionRegularization.hessian ε i j y * f (x-y)
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_comm _ _

theorem exists_convolutionL2 (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    ∃ g : Lp ℝ 2 (volume : Measure Domain), g =ᵐ[volume] convolution ε i j f ∧
      ‖g‖ ≤ (4 * Real.pi^2) * ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  obtain ⟨H,hH⟩ := exists_hessian hε f hf hs (1 : MatrixFiber 1)
  refine ⟨(project j).compLp (H i), ?_, ?_⟩
  · filter_upwards [(project j).coeFn_compLp (H i),(hH i).1] with x hx hHx
    rw [hx,hHx,project_apply,potential_second hε f hf hs]
    exact project_hessian f x i j
  · have hp : ‖(project j).compLp (H i)‖ ≤ ‖H i‖ :=
      ((project j).norm_compLp_le (H i)).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_project_le j) (norm_nonneg (H i)))
    have hb := (hH i).2
    rw [norm_forcing f hf hs] at hb
    exact hp.trans hb

theorem convolution_memLp_two (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    MemLp (convolution ε i j f) 2 (volume : Measure Domain) := by
  obtain ⟨g,hg,_⟩ := exists_convolutionL2 hε f hf hs i j
  exact (Lp.memLp g).ae_eq hg

def convolutionL2 (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    Lp ℝ 2 (volume : Measure Domain) := (convolution_memLp_two hε f hf hs i j).toLp _

theorem convolutionL2_ae (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    convolutionL2 hε f hf hs i j =ᵐ[volume] convolution ε i j f := MemLp.coeFn_toLp _

theorem norm_convolutionL2_le (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    ‖convolutionL2 hε f hf hs i j‖ ≤
      (4 * Real.pi^2) * ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  obtain ⟨g,hg,hb⟩ := exists_convolutionL2 hε f hf hs i j
  have he : convolutionL2 hε f hf hs i j = g := Lp.ext ((convolutionL2_ae hε f hf hs i j).trans hg.symm)
  rw [he]
  exact hb

end
end YangMillsUniqueness.Spatial.NewtonRegularizedL2Scalar
