import YangMillsUniqueness.Spatial.NewtonCZKernel
import YangMillsUniqueness.Spatial.NewtonHardTruncationL2Complex
import YangMillsUniqueness.Spatial.NewtonHardTruncationL2All

/-!
# The actual Newton truncation as a Carleson Calderon--Zygmund operator

The two literal integral formulas agree. Their strict and non-strict
cutoffs differ on a sphere, which has Lebesgue measure zero. The proved
complex L2 bound therefore applies to the imported operator on compact
smooth forcing. Constructed density and the actual fixed-scale L2 kernel
then give strong type `(2,2)` on every L2 input and weak type `(1,1)` on
bounded functions supported on a set of finite measure.
-/

namespace YangMillsUniqueness.Spatial.NewtonCZOperator
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonTruncationComparison NewtonCZKernel
open scoped ENNReal NNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem l2_constant_le : ENNReal.ofReal (136 * Real.pi^2) ≤ (C_Ts 4 : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have hp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  norm_num [C_Ts]
  nlinarith

theorem ae_not_sphere (x : Domain) (r : ℝ) :
    ∀ᵐ y ∂(volume : Measure Domain), y ∉ sphere x r := by
  exact compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume x r)

/-- Equality of the actual convolution and the imported truncated operator. -/
theorem convolution_eq_czOperator (ε : ℝ) (i j : Fin 4) (f : Domain → ℂ) :
    NewtonHardTruncationL2Complex.convolution ε i j f = czOperator (complexKernel i j) ε f := by
  funext x
  change (∫ t, hardTruncation ε i j t • f (x-t)) =
    ∫ y in (ball x ε)ᶜ, complexKernel i j x y * f y
  rw [← integral_sub_left_eq_self (fun t => hardTruncation ε i j t • f (x-t)) volume x]
  simp only [sub_sub_cancel]
  rw [← integral_indicator measurableSet_ball.compl]
  apply integral_congr_ae
  filter_upwards [ae_not_sphere x ε] with y hy
  have hnorm : ‖x-y‖ = dist y x := by rw [← dist_eq_norm,dist_comm]
  have hne : dist y x ≠ ε := hy
  by_cases hb : y ∈ ball x ε
  · have hn : ¬ε < ‖x-y‖ := by rw [hnorm]; exact not_lt.mpr (mem_ball.mp hb).le
    simp only [hardTruncation,ite_eq_right hn,zero_smul,
      indicator_of_notMem (notMem_compl_iff.mpr hb)]
  · have hn : ε < ‖x-y‖ := by
      rw [hnorm]
      exact lt_of_le_of_ne (le_of_not_gt (fun h => hb (mem_ball.mpr h))) hne.symm
    simp only [hardTruncation,ite_eq_left hn,indicator_of_mem (show y ∈ (ball x ε)ᶜ from hb),
      complexKernel,FourDimensionalNewtonKernelRegularity.kernel,Complex.real_smul]

theorem smooth_convolution_memLp_two {ε : ℝ} (hε : 0 < ε) (f : Domain → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    MemLp (czOperator (complexKernel i j) ε f) 2 (volume : Measure Domain) := by
  rw [← convolution_eq_czOperator]
  exact NewtonHardTruncationL2Complex.convolution_memLp_two hε f hf hs i j

theorem smooth_eLpNorm_le {ε : ℝ} (hε : 0 < ε) (f : Domain → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    eLpNorm (czOperator (complexKernel i j) ε f) 2 volume ≤
      ENNReal.ofReal (136 * Real.pi^2) * eLpNorm f 2 volume := by
  have hb := ENNReal.ofReal_le_ofReal
    (NewtonHardTruncationL2Complex.norm_convolutionL2_le hε f hf hs i j)
  rw [ENNReal.ofReal_mul (by positivity),ofReal_norm,ofReal_norm,
    Lp.enorm_def,Lp.enorm_def,
    eLpNorm_congr_ae (NewtonHardTruncationL2Complex.convolutionL2_ae hε f hf hs i j),
    eLpNorm_congr_ae (NewtonRegularizedL2Convolution.forcingL2_ae f hf hs),
    convolution_eq_czOperator] at hb
  exact hb

/-- Uniform strong type `(2,2)` for the actual Newton operator. -/
theorem strong_two {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) :
    HasStrongType (czOperator (complexKernel i j) ε) 2 2 volume volume (C_Ts 4) := by
  intro f hf
  rw [← convolution_eq_czOperator]
  exact ⟨(NewtonHardTruncationL2All.complex_memLp hε i j hf).aestronglyMeasurable,
    (NewtonHardTruncationL2All.complex_eLpNorm_le hε i j hf).trans
      (mul_le_mul_left l2_constant_le _)⟩

theorem bounded_strong_two {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) :
    HasBoundedStrongType (czOperator (complexKernel i j) ε) 2 2 volume volume (C_Ts 4) :=
  (strong_two hε i j).hasBoundedStrongType

/-- The actual C-Z weak `(1,1)` estimate, with every analytic premise proved. -/
theorem bounded_weak_one {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) :
    HasBoundedWeakType (czOperator (complexKernel i j) ε) 1 1 volume volume (C10_0_3 4) :=
  czOperator_weak_1_1 (by norm_num : 4 ≤ 4) hε (bounded_strong_two hε i j)

end
end YangMillsUniqueness.Spatial.NewtonCZOperator
