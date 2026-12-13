import YangMillsUniqueness.Spatial.NewtonHardTruncationL2
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Actual complex L2 control of the hard-truncated Newton Hessian

Real and imaginary parts reduce the literal complex-valued convolution
to the two constructed real scalar convolutions. Both coordinate maps
are contractions on L2, giving the uniform constant `136 pi squared`.
The forcing in this module is smooth with compact support; passage to
arbitrary L2 forcing is a separate density argument.
-/

namespace YangMillsUniqueness.Spatial.NewtonHardTruncationL2Complex
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonTruncationComparison
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {ε : ℝ}

theorem smooth_re {f : Domain → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf

theorem smooth_im {f : Domain → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf

theorem compact_re {f : Domain → ℂ} (hs : HasCompactSupport f) :
    HasCompactSupport (fun x => (f x).re) := hs.comp_left (by simp)

theorem compact_im {f : Domain → ℂ} (hs : HasCompactSupport f) :
    HasCompactSupport (fun x => (f x).im) := hs.comp_left (by simp)

def convolution (ε : ℝ) (i j : Fin 4) (f : Domain → ℂ) : Domain → ℂ :=
  hardTruncation ε i j ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f

theorem convolution_split (hε : 0 < ε) (f : Domain → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (i j : Fin 4) (x : Domain) :
    convolution ε i j f x =
      (NewtonHardTruncationL2.convolution ε i j (fun z => (f z).re) x : ℂ) +
        (NewtonHardTruncationL2.convolution ε i j (fun z => (f z).im) x : ℂ)*Complex.I := by
  have hi := (hs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (NewtonHardTruncationL2.hardTruncation_locallyIntegrable hε i j) hf x).integrable
  change (∫ t : Domain, hardTruncation ε i j t • f (x-t)) =
    ((∫ t : Domain, hardTruncation ε i j t * (f (x-t)).re : ℝ) : ℂ) +
      ((∫ t : Domain, hardTruncation ε i j t * (f (x-t)).im : ℝ) : ℂ) * Complex.I
  have h := (integral_re_add_im hi).symm
  convert h using 1
  all_goals
    simp only [ContinuousLinearMap.lsmul_apply, RCLike.smul_re, RCLike.smul_im,
      RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, RCLike.I_to_complex, smul_eq_mul]
  rfl

theorem forcing_re_eq (f : Domain → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    NewtonRegularizedL2Convolution.forcingL2 (fun x => (f x).re) (smooth_re hf) (compact_re hs) =
      Complex.reCLM.compLp (NewtonRegularizedL2Convolution.forcingL2 f hf hs) := by
  apply Lp.ext
  filter_upwards [NewtonRegularizedL2Convolution.forcingL2_ae (fun x => (f x).re) (smooth_re hf) (compact_re hs),
    Complex.reCLM.coeFn_compLp (NewtonRegularizedL2Convolution.forcingL2 f hf hs),
    NewtonRegularizedL2Convolution.forcingL2_ae f hf hs] with x hr hc hf'
  rw [hr,hc,hf']
  rfl

theorem forcing_im_eq (f : Domain → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    NewtonRegularizedL2Convolution.forcingL2 (fun x => (f x).im) (smooth_im hf) (compact_im hs) =
      Complex.imCLM.compLp (NewtonRegularizedL2Convolution.forcingL2 f hf hs) := by
  apply Lp.ext
  filter_upwards [NewtonRegularizedL2Convolution.forcingL2_ae (fun x => (f x).im) (smooth_im hf) (compact_im hs),
    Complex.imCLM.coeFn_compLp (NewtonRegularizedL2Convolution.forcingL2 f hf hs),
    NewtonRegularizedL2Convolution.forcingL2_ae f hf hs] with x hr hc hf'
  rw [hr,hc,hf']
  rfl

theorem norm_forcing_re_le (f : Domain → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    ‖NewtonRegularizedL2Convolution.forcingL2 (fun x => (f x).re) (smooth_re hf) (compact_re hs)‖ ≤
      ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  rw [forcing_re_eq]
  simpa only [Complex.reCLM_norm,one_mul] using
    Complex.reCLM.norm_compLp_le (NewtonRegularizedL2Convolution.forcingL2 f hf hs)

theorem norm_forcing_im_le (f : Domain → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    ‖NewtonRegularizedL2Convolution.forcingL2 (fun x => (f x).im) (smooth_im hf) (compact_im hs)‖ ≤
      ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  rw [forcing_im_eq]
  simpa only [Complex.imCLM_norm,one_mul] using
    Complex.imCLM.norm_compLp_le (NewtonRegularizedL2Convolution.forcingL2 f hf hs)

theorem norm_ofRealLp_le (g : Lp ℝ 2 (volume : Measure Domain)) :
    ‖Complex.ofRealCLM.compLp g‖ ≤ ‖g‖ := by
  simpa only [Complex.ofRealCLM_norm,one_mul] using Complex.ofRealCLM.norm_compLp_le g

theorem exists_convolutionL2 (hε : 0 < ε) (f : Domain → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    ∃ g : Lp ℂ 2 (volume : Measure Domain), g =ᵐ[volume] convolution ε i j f ∧
      ‖g‖ ≤ (136 * Real.pi^2) * ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  let a := NewtonHardTruncationL2.convolutionL2 hε (fun x => (f x).re) (smooth_re hf) (compact_re hs) i j
  let b := NewtonHardTruncationL2.convolutionL2 hε (fun x => (f x).im) (smooth_im hf) (compact_im hs) i j
  let A := Complex.ofRealCLM.compLp a
  let B := Complex.ofRealCLM.compLp b
  refine ⟨A+Complex.I • B,?_,?_⟩
  · filter_upwards [Lp.coeFn_add A (Complex.I • B),Lp.coeFn_smul Complex.I B,
      Complex.ofRealCLM.coeFn_compLp a,Complex.ofRealCLM.coeFn_compLp b,
      NewtonHardTruncationL2.convolutionL2_ae hε (fun x => (f x).re) (smooth_re hf) (compact_re hs) i j,
      NewtonHardTruncationL2.convolutionL2_ae hε (fun x => (f x).im) (smooth_im hf) (compact_im hs) i j]
      with x ha hs' hA hB har hbr
    rw [ha]
    simp only [Pi.add_apply]
    rw [hs']
    simp only [Pi.smul_apply]
    rw [hA,hB,har,hbr,convolution_split hε f hf.continuous hs]
    simp only [Complex.ofRealCLM_apply,smul_eq_mul,mul_comm]
  · have ha := (norm_ofRealLp_le a).trans
      ((NewtonHardTruncationL2.norm_convolutionL2_le hε (fun x => (f x).re)
        (smooth_re hf) (compact_re hs) i j).trans
        (mul_le_mul_of_nonneg_left (norm_forcing_re_le f hf hs) (by positivity)))
    have hb := (norm_ofRealLp_le b).trans
      ((NewtonHardTruncationL2.norm_convolutionL2_le hε (fun x => (f x).im)
        (smooth_im hf) (compact_im hs) i j).trans
        (mul_le_mul_of_nonneg_left (norm_forcing_im_le f hf hs) (by positivity)))
    calc
      ‖A+Complex.I • B‖ ≤ ‖A‖+‖Complex.I • B‖ := norm_add_le _ _
      _ = ‖A‖+‖B‖ := by rw [norm_smul,Complex.norm_I,one_mul]
      _ ≤ (68*Real.pi^2)*‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ +
          (68*Real.pi^2)*‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := add_le_add ha hb
      _ = _ := by ring

theorem convolution_memLp_two (hε : 0 < ε) (f : Domain → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    MemLp (convolution ε i j f) 2 (volume : Measure Domain) := by
  obtain ⟨g,hg,_⟩ := exists_convolutionL2 hε f hf hs i j
  exact (Lp.memLp g).ae_eq hg

def convolutionL2 (hε : 0 < ε) (f : Domain → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    Lp ℂ 2 (volume : Measure Domain) := (convolution_memLp_two hε f hf hs i j).toLp _

theorem convolutionL2_ae (hε : 0 < ε) (f : Domain → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    convolutionL2 hε f hf hs i j =ᵐ[volume] convolution ε i j f := MemLp.coeFn_toLp _

theorem norm_convolutionL2_le (hε : 0 < ε) (f : Domain → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    ‖convolutionL2 hε f hf hs i j‖ ≤
      (136 * Real.pi^2) * ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  obtain ⟨g,hg,hb⟩ := exists_convolutionL2 hε f hf hs i j
  have he : convolutionL2 hε f hf hs i j = g :=
    Lp.ext ((convolutionL2_ae hε f hf hs i j).trans hg.symm)
  rw [he]
  exact hb

end
end YangMillsUniqueness.Spatial.NewtonHardTruncationL2Complex
