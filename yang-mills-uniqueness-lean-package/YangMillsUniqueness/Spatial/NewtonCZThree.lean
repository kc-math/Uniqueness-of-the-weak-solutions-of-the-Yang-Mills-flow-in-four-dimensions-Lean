import YangMillsUniqueness.Spatial.CubicLpDualTest
import YangMillsUniqueness.Spatial.NewtonCZInterpolationReal
import YangMillsUniqueness.Spatial.NewtonHardTruncationKernelThreeHalves

/-!
# Genuine whole-space cubic Newton duality

For L1, L2 and L3 forcing the actual output is first shown to belong to
L3 using its constructed L2 bound and fixed-scale L-infinity bound. The
explicit dual test `|u| u`, genuine even-kernel Fubini and the constructed
three-halves estimate then give the uniform L3 estimate.
-/

namespace YangMillsUniqueness.Spatial.NewtonCZThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter Function
open WeakCoulombAlignment NewtonConvolutionSymmetry CubicLpDualTest
open scoped ENNReal NNReal Topology Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {ε : ℝ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (3/2)) := ⟨by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  norm_num⟩

local instance : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3/2) := by
  apply ENNReal.holderConjugate_iff.mpr
  have hn : (3/2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩
  have hi := ENNReal.inv_ne_top.mpr hn
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨by finiteness,hi⟩) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) hi]
  norm_num [ENNReal.toReal_inv,ENNReal.toReal_div]

theorem preliminary_memLp_three (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (NewtonHardTruncationL2.convolution ε i j f) 3 volume := by
  exact memLp_three_of_bounded (NewtonHardTruncationL2All.real_memLp hε i j hf2)
    ((10/ε^4)*(∫ y, ‖f y‖)) (Eventually.of_forall fun x => norm_convolution_le hε i j hf1 x)

/-- The actual cubic norm estimate on the dense class L1 intersection L2 intersection L3. -/
theorem real_eLpNorm_le_of_integrable (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hf3 : MemLp f 3 volume) :
    eLpNorm (NewtonHardTruncationL2.convolution ε i j f) 3 volume ≤
      NewtonCZInterpolation.constant*eLpNorm f 3 volume := by
  let u := NewtonHardTruncationL2.convolution ε i j f
  have hu2 : MemLp u 2 volume := NewtonHardTruncationL2All.real_memLp hε i j hf2
  have hu3 : MemLp u 3 volume := preliminary_memLp_three hε i j hf1 hf2
  have hd1 := dual_integrable hu2
  have hd3 := dual_memLp hu3
  have hT := NewtonCZInterpolationReal.real_memLp hε i j hd3
  have hsym := integral_convolution_mul hε i j hf1 hd1
  have hleft : ENNReal.ofReal (∫ x, u x*dual u x) = (eLpNorm u 3 volume)^3 := by
    simp_rw [mul_dual]
    rw [← normThree_cube hu3,ENNReal.ofReal_pow (normThree_nonneg _) 3]
    unfold normThree
    rw [ENNReal.ofReal_toReal hu3.eLpNorm_ne_top]
  have hi : ENNReal.ofReal (∫ x, f x*NewtonHardTruncationL2.convolution ε i j (dual u) x) ≤
      eLpNorm (fun x => f x*NewtonHardTruncationL2.convolution ε i j (dual u) x) 1 volume := by
    calc
      _ ≤ ENNReal.ofReal ‖∫ x, f x*NewtonHardTruncationL2.convolution ε i j (dual u) x‖ :=
        ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ = ‖∫ x, f x*NewtonHardTruncationL2.convolution ε i j (dual u) x‖ₑ := ofReal_norm _
      _ ≤ ∫⁻ x, ‖f x*NewtonHardTruncationL2.convolution ε i j (dual u) x‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = _ := (eLpNorm_one_eq_lintegral_enorm
        (hf3.aestronglyMeasurable.mul hT.aestronglyMeasurable)).symm
  have hholder : eLpNorm (fun x => f x*NewtonHardTruncationL2.convolution ε i j (dual u) x) 1 volume ≤
      eLpNorm f 3 volume*eLpNorm (NewtonHardTruncationL2.convolution ε i j (dual u)) (3/2) volume := by
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.mul_def] using
      (eLpNorm_smul_le_mul_eLpNorm (p := (3 : ℝ≥0∞)) (q := (3/2)) (r := 1)
        hf3.aestronglyMeasurable hT.aestronglyMeasurable)
  have hb : (eLpNorm u 3 volume)^3 ≤
      (NewtonCZInterpolation.constant*eLpNorm f 3 volume)*(eLpNorm u 3 volume)^2 := by
    calc
      _ = ENNReal.ofReal (∫ x, u x*dual u x) := hleft.symm
      _ = ENNReal.ofReal (∫ x, f x*NewtonHardTruncationL2.convolution ε i j (dual u) x) := by rw [hsym]
      _ ≤ _ := hi
      _ ≤ _ := hholder
      _ ≤ eLpNorm f 3 volume*(NewtonCZInterpolation.constant*eLpNorm (dual u) (3/2) volume) := by
        gcongr
        exact NewtonCZInterpolationReal.real_eLpNorm_le hε i j hd3
      _ = _ := by rw [dual_eLpNorm u hu3.aestronglyMeasurable]; ring
  by_cases hz : eLpNorm u 3 volume = 0
  · rw [hz]
    exact bot_le
  apply (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 hz) (ENNReal.pow_ne_top hu3.eLpNorm_ne_top)).mp
  simpa only [pow_succ,pow_two,mul_assoc,mul_comm,mul_left_comm] using hb

def evaluation (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    Lp ℝ 3 (volume : Measure Domain) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume (3/2) 3
    ((NewtonHardTruncationKernelThreeHalves.hardTruncation_memLp_three_halves hε i j).toLp _)).comp
      (Lp.compMeasurePreservingₗᵢ ℝ (fun y : Domain => x-y)
        (volume.measurePreserving_sub_left x)).toContinuousLinearMap

theorem evaluation_apply (hε : 0 < ε) (i j : Fin 4) (x : Domain)
    (q : Lp ℝ 3 (volume : Measure Domain)) :
    evaluation hε i j x q = NewtonHardTruncationL2.convolution ε i j q x := by
  rw [evaluation,ContinuousLinearMap.comp_apply,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(NewtonHardTruncationKernelThreeHalves.hardTruncation_memLp_three_halves hε i j).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving q (volume.measurePreserving_sub_left x)] with y hy hqy
  change ((NewtonHardTruncationKernelThreeHalves.hardTruncation_memLp_three_halves hε i j).toLp _) y •
    (Lp.compMeasurePreserving (fun z : Domain => x-z) (volume.measurePreserving_sub_left x) q) y =
      NewtonTruncationComparison.hardTruncation ε i j y • q (x-y)
  rw [hy,hqy]
  rfl

def simpleApprox (q : Lp ℝ 3 (volume : Measure Domain)) (n : ℕ) : SimpleFunc Domain ℝ :=
  SimpleFunc.approxOn q (Lp.stronglyMeasurable q).measurable (range q ∪ {0}) 0 (by simp) n

theorem simpleApprox_memLp (q : Lp ℝ 3 (volume : Measure Domain)) (n : ℕ) :
    MemLp (simpleApprox q n) 3 (volume : Measure Domain) :=
  SimpleFunc.memLp_approxOn_range (Lp.stronglyMeasurable q).measurable (Lp.memLp q) n

theorem simpleApprox_boundedFiniteSupport (q : Lp ℝ 3 (volume : Measure Domain)) (n : ℕ) :
    BoundedFiniteSupport (simpleApprox q n) volume :=
  ⟨(simpleApprox q n).memLp_top volume,
    (simpleApprox q n).measure_support_lt_top_of_memLp (simpleApprox_memLp q n) (by norm_num) (by norm_num)⟩

def simpleApproxL3 (q : Lp ℝ 3 (volume : Measure Domain)) (n : ℕ) :
    Lp ℝ 3 (volume : Measure Domain) := (simpleApprox_memLp q n).toLp _

theorem simpleApproxL3_ae (q : Lp ℝ 3 (volume : Measure Domain)) (n : ℕ) :
    simpleApproxL3 q n =ᵐ[volume] simpleApprox q n := MemLp.coeFn_toLp _

theorem tendsto_simpleApproxL3 (q : Lp ℝ 3 (volume : Measure Domain)) :
    Tendsto (simpleApproxL3 q) atTop (𝓝 q) := by
  unfold simpleApproxL3 simpleApprox
  simpa only [Lp.toLp_coeFn] using
    SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (3 : ℝ≥0∞) ≠ ∞)
      (Lp.stronglyMeasurable q).measurable (Lp.memLp q)

/-- Uniform whole-space L3 control of every actual hard-truncated Hessian coefficient. -/
theorem real_strong_three (hε : 0 < ε) (i j : Fin 4) :
    HasStrongType (NewtonHardTruncationL2.convolution ε i j) 3 3 volume volume
      NewtonCZInterpolation.constant := by
  intro f hf
  let q : Lp ℝ 3 (volume : Measure Domain) := hf.toLp f
  let F : ℕ → Domain → ℝ := fun n => NewtonHardTruncationL2.convolution ε i j (simpleApprox q n)
  let G : Domain → ℝ := NewtonHardTruncationL2.convolution ε i j q
  have hbfs (n : ℕ) := simpleApprox_boundedFiniteSupport q n
  have hF (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (preliminary_memLp_three hε i j (hbfs n).integrable ((hbfs n).memLp 2)).aestronglyMeasurable
  have he (x : Domain) (n : ℕ) : evaluation hε i j x (simpleApproxL3 q n) = F n x := by
    rw [evaluation_apply]
    exact congrFun (convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
      (EventuallyEq.refl _ _) (simpleApproxL3_ae q n)) x
  have hlim : ∀ᵐ x ∂(volume : Measure Domain), Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    apply Eventually.of_forall
    intro x
    have ht := ((evaluation hε i j x).continuous.tendsto q).comp (tendsto_simpleApproxL3 q)
    change Tendsto (fun n => evaluation hε i j x (simpleApproxL3 q n)) atTop (𝓝 (evaluation hε i j x q)) at ht
    simpa only [he,evaluation_apply] using ht
  have hG : AEStronglyMeasurable G volume := aestronglyMeasurable_of_tendsto_ae atTop hF hlim
  have hbound (n : ℕ) : eLpNorm (F n) 3 volume ≤
      ENNReal.ofReal ((NewtonCZInterpolation.constant : ℝ)*‖simpleApproxL3 q n‖) := by
    have hb := real_eLpNorm_le_of_integrable hε i j (hbfs n).integrable
      ((hbfs n).memLp 2) (simpleApprox_memLp q n)
    have hn : eLpNorm (simpleApprox q n) 3 volume = ENNReal.ofReal ‖simpleApproxL3 q n‖ := by
      rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp (simpleApproxL3 q n)).eLpNorm_ne_top]
      exact eLpNorm_congr_ae (simpleApproxL3_ae q n).symm
    rw [hn] at hb
    simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] using hb
  have hright := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_simpleApproxL3 q).norm.const_mul (NewtonCZInterpolation.constant : ℝ))
  have hnorm : eLpNorm G 3 volume ≤ ENNReal.ofReal ((NewtonCZInterpolation.constant : ℝ)*‖q‖) := by
    calc
      _ ≤ atTop.liminf (fun n => eLpNorm (F n) 3 volume) := Lp.eLpNorm_lim_le_liminf_eLpNorm hF G hG hlim
      _ ≤ atTop.liminf (fun n => ENNReal.ofReal ((NewtonCZInterpolation.constant : ℝ)*‖simpleApproxL3 q n‖)) :=
        liminf_le_liminf (Eventually.of_forall hbound)
      _ = _ := hright.liminf_eq
  have hEq : G = NewtonHardTruncationL2.convolution ε i j f :=
    convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hf.coeFn_toLp
  refine ⟨?_,?_⟩
  · rw [← hEq]
    exact aestronglyMeasurable_of_tendsto_ae atTop hF hlim
  · rw [← hEq]
    apply hnorm.trans_eq
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal,
      show ‖q‖ = (eLpNorm f 3 volume).toReal from Lp.norm_toLp f hf,
      ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

end
end YangMillsUniqueness.Spatial.NewtonCZThree
