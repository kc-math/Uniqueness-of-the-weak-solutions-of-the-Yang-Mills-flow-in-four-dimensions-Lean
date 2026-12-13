import YangMillsUniqueness.Spatial.NewtonHardTruncationKernelL2
import YangMillsUniqueness.Spatial.NewtonHardTruncationL2Complex
import YangMillsUniqueness.Spatial.L2KernelSmoothExtension

/-!
# Uniform hard-truncated Newton Hessian estimates on every L2 input

Actual compact smooth density, point evaluation continuity for the
actual L2 truncation kernel, and Fatou remove the compact smooth forcing
restriction. The resulting estimates apply to every real or complex L2
function. No operator boundedness premise remains.
-/

namespace YangMillsUniqueness.Spatial.NewtonHardTruncationL2All
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonTruncationComparison
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {ε : ℝ}

theorem exists_real (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℝ}
    (hf : MemLp f 2 (volume : Measure Domain)) :
    ∃ g : Lp ℝ 2 (volume : Measure Domain), g =ᵐ[volume] NewtonHardTruncationL2.convolution ε i j f ∧
      ‖g‖ ≤ (68*Real.pi^2)*‖hf.toLp f‖ := by
  exact L2KernelSmoothExtension.exists_bounded_extension_of_memLp
    (NewtonHardTruncationKernelL2.hardTruncation_memLp_two hε i j) (68*Real.pi^2) (by positivity)
    (fun g hg hs => NewtonHardTruncationL2.exists_convolutionL2 hε g hg hs i j) hf

theorem real_memLp (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℝ}
    (hf : MemLp f 2 (volume : Measure Domain)) :
    MemLp (NewtonHardTruncationL2.convolution ε i j f) 2 (volume : Measure Domain) := by
  obtain ⟨g,hg,_⟩ := exists_real hε i j hf
  exact (Lp.memLp g).ae_eq hg

theorem real_eLpNorm_le (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℝ}
    (hf : MemLp f 2 (volume : Measure Domain)) :
    eLpNorm (NewtonHardTruncationL2.convolution ε i j f) 2 volume ≤
      ENNReal.ofReal (68*Real.pi^2)*eLpNorm f 2 volume := by
  exact L2KernelSmoothExtension.eLpNorm_bounded_extension
    (NewtonHardTruncationKernelL2.hardTruncation_memLp_two hε i j) (68*Real.pi^2) (by positivity)
    (fun g hg hs => NewtonHardTruncationL2.exists_convolutionL2 hε g hg hs i j) hf

theorem exists_complex (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℂ}
    (hf : MemLp f 2 (volume : Measure Domain)) :
    ∃ g : Lp ℂ 2 (volume : Measure Domain), g =ᵐ[volume] NewtonHardTruncationL2Complex.convolution ε i j f ∧
      ‖g‖ ≤ (136*Real.pi^2)*‖hf.toLp f‖ := by
  exact L2KernelSmoothExtension.exists_bounded_extension_of_memLp
    (NewtonHardTruncationKernelL2.hardTruncation_memLp_two hε i j) (136*Real.pi^2) (by positivity)
    (fun g hg hs => NewtonHardTruncationL2Complex.exists_convolutionL2 hε g hg hs i j) hf

theorem complex_memLp (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℂ}
    (hf : MemLp f 2 (volume : Measure Domain)) :
    MemLp (NewtonHardTruncationL2Complex.convolution ε i j f) 2 (volume : Measure Domain) := by
  obtain ⟨g,hg,_⟩ := exists_complex hε i j hf
  exact (Lp.memLp g).ae_eq hg

theorem complex_eLpNorm_le (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℂ}
    (hf : MemLp f 2 (volume : Measure Domain)) :
    eLpNorm (NewtonHardTruncationL2Complex.convolution ε i j f) 2 volume ≤
      ENNReal.ofReal (136*Real.pi^2)*eLpNorm f 2 volume := by
  exact L2KernelSmoothExtension.eLpNorm_bounded_extension
    (NewtonHardTruncationKernelL2.hardTruncation_memLp_two hε i j) (136*Real.pi^2) (by positivity)
    (fun g hg hs => NewtonHardTruncationL2Complex.exists_convolutionL2 hε g hg hs i j) hf

end
end YangMillsUniqueness.Spatial.NewtonHardTruncationL2All
