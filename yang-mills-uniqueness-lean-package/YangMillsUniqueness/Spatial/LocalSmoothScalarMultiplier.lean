import YangMillsUniqueness.Spatial.LocalSmoothWeakGradient
import YangMillsUniqueness.Spatial.WeakCutoff
import YangMillsUniqueness.Spatial.WeakSobolevClosed

/-!
# Smooth scalar multiplication on arbitrary finite-volume open domains

The product rule is proved by actual compact scalar tests. Neither
global smooth extension of the multiplier nor graph approximation on
the domain is assumed. The differentiated multiplier term is retained.
-/

namespace YangMillsUniqueness.Spatial.LocalSmoothScalarMultiplier
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakCutoff
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

theorem smooth_smul_on_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set Domain} (hU : IsOpen U) {φ : Domain → ℝ} {f : Domain → V}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hs : tsupport φ ⊆ U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have he : (fun y => φ y • f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds (fun h => hx (hs h))] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem testDerivative_product {U : Set Domain} (hU : IsOpen U)
    {φ f : Domain → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : Domain} (hx : x ∈ U) (i : Fin 4) :
    testDerivative (fun y => φ y * f y) x i = testDerivative φ x i * f x + φ x * testDerivative f x i := by
  unfold testDerivative
  rw [fderiv_fun_mul (hφ.differentiable (by simp) x)
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem weakGradient_product (hU : IsOpen U) {f : Domain → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hw : WeakGradient U q D) :
    WeakGradient U (fun x => f x • q x) (cutoffGradient f q D) := by
  intro φ hφ hs hu i
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x * f x) :=
    smooth_smul_on_support hU hφ hf hu
  have hcφ : Continuous (fun x => testDerivative φ x i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsDφ : tsupport (fun x => testDerivative φ x i) ⊆ tsupport φ := by
    apply closure_minimal
    · intro x hx
      by_contra hn
      exact hx (by simp only [testDerivative, fderiv_of_notMem_tsupport ℝ hn, zero_apply])
    · exact isClosed_tsupport φ
  have hcf : ContinuousOn (fun x => testDerivative f x i) U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hA : Continuous (fun x => testDerivative φ x i * f x) :=
    LocalSmoothWeakGradient.continuous_smul_on_support hU hcφ hf.continuousOn (hsDφ.trans hu)
  have hB : Continuous (fun x => φ x * testDerivative f x i) :=
    LocalSmoothWeakGradient.continuous_smul_on_support hU hφ.continuous hcf hu
  have hiA : Integrable (fun x => (testDerivative φ x i * f x) • q x) (domainMeasure U) :=
    (hq.integrable (by norm_num)).smul_of_top_right
      (hA.memLp_top_of_hasCompactSupport (hs.fderiv_apply ℝ _).mul_right _)
  have hiB : Integrable (fun x => (φ x * testDerivative f x i) • q x) (domainMeasure U) :=
    (hq.integrable (by norm_num)).smul_of_top_right
      (hB.memLp_top_of_hasCompactSupport hs.mul_right _)
  have hDi : MemLp (fun x => D x i) 2 (domainMeasure U) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' hD
  have hiC : Integrable (fun x => (φ x * f x) • D x i) (domainMeasure U) :=
    (hDi.integrable (by norm_num)).smul_of_top_right
      (hψ.continuous.memLp_top_of_hasCompactSupport hs.mul_right _)
  have ht := (hw (fun x => φ x * f x) hψ hs.mul_right (tsupport_mul_subset_left.trans hu) i).2.2
  have ht' : (∫ x, (testDerivative φ x i * f x) • q x + (φ x * testDerivative f x i) • q x ∂domainMeasure U) =
      -(∫ x, (φ x * f x) • D x i ∂domainMeasure U) := by
    rw [← ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [testDerivative_product hU hφ hf hx i, add_smul]
  rw [integral_add hiA hiB] at ht'
  have he1 : (fun x => testDerivative φ x i • (f x • q x)) =
      (fun x => (testDerivative φ x i * f x) • q x) := by funext x; rw [smul_smul]
  have he2 : (fun x => φ x • cutoffGradient f q D x i) =
      (fun x => (φ x * testDerivative f x i) • q x + (φ x * f x) • D x i) := by
    funext x
    simp only [cutoffGradient_apply, smul_add, smul_smul]
  refine ⟨he1 ▸ hiA, he2 ▸ hiB.add hiC, ?_⟩
  rw [he1, he2, integral_add hiB hiC]
  rw [eq_neg_iff_add_eq_zero, ← add_assoc, ht', neg_add_cancel]

end
end YangMillsUniqueness.Spatial.LocalSmoothScalarMultiplier
