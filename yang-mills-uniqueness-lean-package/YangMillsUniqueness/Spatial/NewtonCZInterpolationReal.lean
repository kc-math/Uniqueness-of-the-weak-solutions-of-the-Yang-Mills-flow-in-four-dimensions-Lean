import YangMillsUniqueness.Spatial.NewtonCZInterpolation

/-!
# Real scalar strong three-halves Newton truncation estimate

The isometric real-to-complex embedding commutes with the literal
Bochner integral, even without an integrability premise. Thus the actual
complex estimate gives the same constant for real scalar forcing.
-/

namespace YangMillsUniqueness.Spatial.NewtonCZInterpolationReal
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonTruncationComparison
open scoped ENNReal NNReal Topology Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {ε : ℝ}

theorem convolution_ofReal (ε : ℝ) (i j : Fin 4) (f : Domain → ℝ) :
    NewtonHardTruncationL2Complex.convolution ε i j (fun x => (f x : ℂ)) =
      fun x => (NewtonHardTruncationL2.convolution ε i j f x : ℂ) := by
  funext x
  unfold NewtonHardTruncationL2Complex.convolution NewtonHardTruncationL2.convolution
  simp only [convolution_def,ContinuousLinearMap.lsmul_apply,Complex.real_smul,
    ← Complex.ofReal_mul,smul_eq_mul]
  exact integral_complex_ofReal

theorem eLpNorm_ofReal (f : Domain → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (f x : ℂ)) p (volume : Measure Domain) = eLpNorm f p volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · exact eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
      (Eventually.of_forall fun x => Complex.norm_real (f x))
  · have hc : ¬ AEStronglyMeasurable (fun x => (f x : ℂ)) volume := by
      intro hc
      exact hf (by simpa only [Function.comp_def, Complex.ofReal_re] using
        Complex.continuous_re.comp_aestronglyMeasurable hc)
    rw [eLpNorm_of_not_aestronglyMeasurable hc, eLpNorm_of_not_aestronglyMeasurable hf]

theorem real_memLp (hε : 0 < ε) (i j : Fin 4)
    {f : Domain → ℝ} (hf : MemLp f (3/2) (volume : Measure Domain)) :
    MemLp (NewtonHardTruncationL2.convolution ε i j f) (3/2) volume := by
  have hc : MemLp (fun x => (f x : ℂ)) (3/2) (volume : Measure Domain) := hf.ofReal
  have hm := Complex.reCLM.comp_memLp'
    (NewtonCZInterpolation.convolution_memLp_three_halves hε i j hc)
  rw [convolution_ofReal ε i j f] at hm
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using hm

theorem real_eLpNorm_le (hε : 0 < ε) (i j : Fin 4)
    {f : Domain → ℝ} (hf : MemLp f (3/2) (volume : Measure Domain)) :
    eLpNorm (NewtonHardTruncationL2.convolution ε i j f) (3/2) volume ≤
      NewtonCZInterpolation.constant*eLpNorm f (3/2) volume := by
  have hc : MemLp (fun x => (f x : ℂ)) (3/2) (volume : Measure Domain) := hf.ofReal
  have hb := NewtonCZInterpolation.convolution_eLpNorm_le hε i j hc
  rw [convolution_ofReal ε i j f,eLpNorm_ofReal,eLpNorm_ofReal] at hb
  exact hb

end
end YangMillsUniqueness.Spatial.NewtonCZInterpolationReal
