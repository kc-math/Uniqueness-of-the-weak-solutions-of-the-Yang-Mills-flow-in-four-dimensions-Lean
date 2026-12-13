import YangMillsUniqueness.Spatial.NewtonCZOperator
import YangMillsUniqueness.Spatial.WeakNormFatou
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The Newton weak endpoint on every L1 input

At each positive truncation radius the actual Hessian kernel is bounded.
Literal convolution point evaluation is therefore continuous on L1.
Finite-measure simple approximations remove the bounded-input restriction
from the constructed Calderon--Zygmund endpoint estimate.
-/

namespace YangMillsUniqueness.Spatial.NewtonCZWeakOne
noncomputable section
open MeasureTheory Geometry Set Metric Filter Function TopologicalSpace ENNReal
open WeakCoulombAlignment NewtonTruncationComparison NewtonCZKernel NewtonCZOperator
open scoped ENNReal NNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {ε : ℝ}

theorem norm_hardTruncation_le (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    ‖hardTruncation ε i j x‖ ≤ 10/ε^4 := by
  unfold hardTruncation
  split_ifs with hx
  · have hn := hε.trans hx
    calc
      _ ≤ 10/‖x‖^4 := FourDimensionalNewtonKernel.norm_hessian_le_inverse_four i j
        (norm_pos_iff.mp hn)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hε 4)
        (pow_le_pow_left₀ hε.le hx.le 4)
  · simp only [norm_zero]
    positivity

theorem hardTruncation_memLp_top (hε : 0 < ε) (i j : Fin 4) :
    MemLp (hardTruncation ε i j) ∞ (volume : Measure Domain) := by
  apply memLp_top_of_bound
    (NewtonHardTruncationKernelL2.hardTruncation_measurable hε i j).aestronglyMeasurable (10/ε^4)
  exact Eventually.of_forall (norm_hardTruncation_le hε i j)

/-- Actual convolution point evaluation is an L1-continuous linear map. -/
def evaluation (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    Lp ℂ 1 (volume : Measure Domain) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume ∞ 1
    ((hardTruncation_memLp_top hε i j).toLp _)).comp
      (Lp.compMeasurePreservingₗᵢ ℝ (fun y : Domain => x-y)
        (volume.measurePreserving_sub_left x)).toContinuousLinearMap

theorem evaluation_apply (hε : 0 < ε) (i j : Fin 4) (x : Domain)
    (q : Lp ℂ 1 (volume : Measure Domain)) :
    evaluation hε i j x q = NewtonHardTruncationL2Complex.convolution ε i j q x := by
  rw [evaluation,ContinuousLinearMap.comp_apply,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(hardTruncation_memLp_top hε i j).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving q (volume.measurePreserving_sub_left x)] with y hy hqy
  change ((hardTruncation_memLp_top hε i j).toLp _) y •
    (Lp.compMeasurePreserving (fun z : Domain => x-z) (volume.measurePreserving_sub_left x) q) y =
      hardTruncation ε i j y • q (x-y)
  rw [hy,hqy]
  rfl

def simpleApprox (q : Lp ℂ 1 (volume : Measure Domain)) (n : ℕ) : SimpleFunc Domain ℂ :=
  SimpleFunc.approxOn q (Lp.stronglyMeasurable q).measurable (range q ∪ {0}) 0 (by simp) n

theorem simpleApprox_memLp (q : Lp ℂ 1 (volume : Measure Domain)) (n : ℕ) :
    MemLp (simpleApprox q n) 1 (volume : Measure Domain) := by
  letI : SeparableSpace (range q ∪ {0} : Set ℂ) :=
    (Lp.stronglyMeasurable q).separableSpace_range_union_singleton
  exact SimpleFunc.memLp_approxOn_range (Lp.stronglyMeasurable q).measurable (Lp.memLp q) n

theorem simpleApprox_boundedFiniteSupport (q : Lp ℂ 1 (volume : Measure Domain)) (n : ℕ) :
    BoundedFiniteSupport (simpleApprox q n) volume :=
  ⟨(simpleApprox q n).memLp_top volume,
    (simpleApprox q n).measure_support_lt_top_of_memLp (simpleApprox_memLp q n) one_ne_zero one_ne_top⟩

def simpleApproxL1 (q : Lp ℂ 1 (volume : Measure Domain)) (n : ℕ) :
    Lp ℂ 1 (volume : Measure Domain) := (simpleApprox_memLp q n).toLp _

theorem simpleApproxL1_ae (q : Lp ℂ 1 (volume : Measure Domain)) (n : ℕ) :
    simpleApproxL1 q n =ᵐ[volume] simpleApprox q n := MemLp.coeFn_toLp _

theorem simpleApprox_eLpNorm (q : Lp ℂ 1 (volume : Measure Domain)) (n : ℕ) :
    eLpNorm (simpleApprox q n) 1 volume = ENNReal.ofReal ‖simpleApproxL1 q n‖ := by
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp (simpleApproxL1 q n)).eLpNorm_ne_top]
  exact eLpNorm_congr_ae (simpleApproxL1_ae q n).symm

theorem tendsto_simpleApproxL1 (q : Lp ℂ 1 (volume : Measure Domain)) :
    Tendsto (simpleApproxL1 q) atTop (𝓝 q) := by
  letI : SeparableSpace (range q ∪ {0} : Set ℂ) :=
    (Lp.stronglyMeasurable q).separableSpace_range_union_singleton
  unfold simpleApproxL1 simpleApprox
  simpa only [Lp.toLp_coeFn] using
    SimpleFunc.tendsto_approxOn_range_Lp one_ne_top (Lp.stronglyMeasurable q).measurable (Lp.memLp q)

theorem czOperator_tendsto (hε : 0 < ε) (i j : Fin 4)
    (q : Lp ℂ 1 (volume : Measure Domain)) (x : Domain) :
    Tendsto (fun n => czOperator (complexKernel i j) ε (simpleApprox q n) x) atTop
      (𝓝 (czOperator (complexKernel i j) ε q x)) := by
  have he (n : ℕ) : evaluation hε i j x (simpleApproxL1 q n) =
      czOperator (complexKernel i j) ε (simpleApprox q n) x := by
    rw [evaluation_apply,← convolution_eq_czOperator]
    exact congrFun (convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
      (EventuallyEq.refl _ _) (simpleApproxL1_ae q n)) x
  have ht := ((evaluation hε i j x).continuous.tendsto q).comp (tendsto_simpleApproxL1 q)
  change Tendsto (fun n => evaluation hε i j x (simpleApproxL1 q n)) atTop
    (𝓝 (evaluation hε i j x q)) at ht
  simpa only [he,evaluation_apply,convolution_eq_czOperator] using ht

/-- Uniform weak type `(1,1)` on every L1 input for the actual Newton truncation. -/
theorem weak_one (hε : 0 < ε) (i j : Fin 4) :
    HasWeakType (czOperator (complexKernel i j) ε) 1 1 volume volume (C10_0_3 4) := by
  intro f hf
  let q : Lp ℂ 1 (volume : Measure Domain) := hf.toLp f
  let F : ℕ → Domain → ℂ := fun n => czOperator (complexKernel i j) ε (simpleApprox q n)
  let G : Domain → ℂ := czOperator (complexKernel i j) ε q
  have hF (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (bounded_weak_one hε i j (simpleApprox q n) (simpleApprox_boundedFiniteSupport q n)).1
  have hlim : ∀ᵐ x ∂(volume : Measure Domain), Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
    Eventually.of_forall fun x => czOperator_tendsto hε i j q x
  have hbound (n : ℕ) : wnorm (F n) 1 volume ≤
      ENNReal.ofReal ((C10_0_3 4 : ℝ)*‖simpleApproxL1 q n‖) := by
    have hb := (bounded_weak_one hε i j (simpleApprox q n)
      (simpleApprox_boundedFiniteSupport q n)).2
    rw [simpleApprox_eLpNorm] at hb
    simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] using hb
  have hright := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_simpleApproxL1 q).norm.const_mul (C10_0_3 4 : ℝ))
  have hnorm : wnorm G 1 volume ≤ ENNReal.ofReal ((C10_0_3 4 : ℝ)*‖q‖) := by
    calc
      _ ≤ atTop.liminf (fun n => wnorm (F n) 1 volume) :=
        WeakNormFatou.wnorm_lim_le_liminf hF hlim
      _ ≤ atTop.liminf (fun n => ENNReal.ofReal ((C10_0_3 4 : ℝ)*‖simpleApproxL1 q n‖)) :=
        liminf_le_liminf (Eventually.of_forall hbound)
      _ = _ := hright.liminf_eq
  have he : G = czOperator (complexKernel i j) ε f := by
    dsimp [G]
    rw [← convolution_eq_czOperator,← convolution_eq_czOperator]
    exact convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hf.coeFn_toLp
  refine ⟨?_,?_⟩
  · rw [← he]
    exact aestronglyMeasurable_of_tendsto_ae atTop hF hlim
  · rw [← he]
    apply hnorm.trans_eq
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal,
      show ‖q‖ = (eLpNorm f 1 volume).toReal from Lp.norm_toLp f hf,
      ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

end
end YangMillsUniqueness.Spatial.NewtonCZWeakOne
