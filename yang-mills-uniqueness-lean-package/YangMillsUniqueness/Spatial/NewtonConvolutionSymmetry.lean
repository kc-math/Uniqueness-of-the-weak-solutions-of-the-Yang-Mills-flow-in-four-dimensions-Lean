import YangMillsUniqueness.Spatial.NewtonCZWeakOne

/-!
# Genuine symmetry of hard-truncated Newton convolution

The actual even Hessian kernel gives a symmetric bilinear integral for
every pair of L1 inputs. Its boundedness at a positive cutoff makes the
double integral absolutely integrable, so this is a Fubini identity for
the literal convolution, rather than an assumed self-adjoint operator.
-/

namespace YangMillsUniqueness.Spatial.NewtonConvolutionSymmetry
noncomputable section
open MeasureTheory Geometry Set Metric Filter Function
open WeakCoulombAlignment NewtonTruncationComparison
open scoped ENNReal NNReal Topology Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {ε : ℝ}

theorem hardTruncation_neg (ε : ℝ) (i j : Fin 4) (x : Domain) :
    hardTruncation ε i j (-x) = hardTruncation ε i j x := by
  unfold hardTruncation
  rw [norm_neg,FourDimensionalNewtonKernelRegularity.hessian_neg]

theorem hardTruncation_sub_comm (ε : ℝ) (i j : Fin 4) (x y : Domain) :
    hardTruncation ε i j (x-y) = hardTruncation ε i j (y-x) := by
  rw [show x-y = -(y-x) by abel,hardTruncation_neg]

theorem convolution_eq (ε : ℝ) (i j : Fin 4) (f : Domain → ℝ) (x : Domain) :
    NewtonHardTruncationL2.convolution ε i j f x =
      ∫ y, hardTruncation ε i j (x-y)*f y := by
  change (∫ y, hardTruncation ε i j y*f (x-y)) = _
  rw [← integral_sub_left_eq_self (fun y => hardTruncation ε i j y*f (x-y)) volume x]
  simp only [sub_sub_cancel]

theorem integrable_integrand (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℝ}
    (hf : Integrable f volume) (x : Domain) :
    Integrable (fun y => hardTruncation ε i j (x-y)*f y) volume := by
  have hm : AEStronglyMeasurable (fun y => hardTruncation ε i j (x-y)*f y) volume :=
    ((NewtonHardTruncationKernelL2.hardTruncation_measurable hε i j).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  apply (hf.norm.const_mul (10/ε^4)).mono' hm
  exact Eventually.of_forall fun y => by
    change ‖hardTruncation ε i j (x-y)*f y‖ ≤ (10/ε^4)*‖f y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (NewtonCZWeakOne.norm_hardTruncation_le hε i j (x-y)) (norm_nonneg _)

theorem norm_convolution_le (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℝ}
    (hf : Integrable f volume) (x : Domain) :
    ‖NewtonHardTruncationL2.convolution ε i j f x‖ ≤ (10/ε^4)*(∫ y, ‖f y‖) := by
  rw [convolution_eq,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun y => norm_nonneg _
  · exact hf.norm.const_mul _
  · exact Eventually.of_forall fun y => by
      change ‖hardTruncation ε i j (x-y)*f y‖ ≤ (10/ε^4)*‖f y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (NewtonCZWeakOne.norm_hardTruncation_le hε i j (x-y)) (norm_nonneg _)

theorem product_integrable (hε : 0 < ε) (i j : Fin 4) {f g : Domain → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun p : Domain × Domain => hardTruncation ε i j (p.1-p.2)*f p.2*g p.1)
      (volume.prod volume) := by
  have hm := (((NewtonHardTruncationKernelL2.hardTruncation_measurable hε i j).comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd).mul hg.aestronglyMeasurable.comp_fst
  apply ((hg.norm.mul_prod hf.norm).const_mul (10/ε^4)).mono' hm
  exact Eventually.of_forall fun p => by
    change ‖hardTruncation ε i j (p.1-p.2)*f p.2*g p.1‖ ≤
      (10/ε^4)*(‖g p.1‖*‖f p.2‖)
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ((10/ε^4)*‖f p.2‖)*‖g p.1‖ := by
        gcongr
        exact NewtonCZWeakOne.norm_hardTruncation_le hε i j (p.1-p.2)
      _ = (10/ε^4)*(‖g p.1‖*‖f p.2‖) := by ring

/-- Actual whole-space self-adjointness on L1 inputs, justified by Fubini. -/
theorem integral_convolution_mul (hε : 0 < ε) (i j : Fin 4) {f g : Domain → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ x, NewtonHardTruncationL2.convolution ε i j f x*g x) =
      ∫ x, f x*NewtonHardTruncationL2.convolution ε i j g x := by
  simp_rw [convolution_eq]
  calc
    _ = ∫ x, ∫ y, hardTruncation ε i j (x-y)*f y*g x := by
      simp only [integral_mul_const]
    _ = ∫ y, ∫ x, hardTruncation ε i j (x-y)*f y*g x :=
      integral_integral_swap (product_integrable hε i j hf hg)
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change (∫ x, hardTruncation ε i j (x-y)*f y*g x) =
          f y*(∫ x, hardTruncation ε i j (y-x)*g x)
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change hardTruncation ε i j (x-y)*f y*g x = f y*(hardTruncation ε i j (y-x)*g x)
          rw [hardTruncation_sub_comm ε i j x y]
          ring

end
end YangMillsUniqueness.Spatial.NewtonConvolutionSymmetry
