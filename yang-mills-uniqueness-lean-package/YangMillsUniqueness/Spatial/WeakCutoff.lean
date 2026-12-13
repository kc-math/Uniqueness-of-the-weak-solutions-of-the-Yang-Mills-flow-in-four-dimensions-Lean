import YangMillsUniqueness.Spatial.SmoothWeakGradient
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Genuine weak cutoff product rule

A compact smooth scalar cutoff supported inside the domain gives a global
weak Sobolev field. Its derivative includes the differentiated-cutoff term.
The original field is never asserted to have a global weak zero extension.
-/

namespace YangMillsUniqueness.Spatial.WeakCutoff
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

/-- Euclidean coordinate gradient of the scalar cutoff. -/
def scalarGradient (χ : Domain → ℝ) (x : Domain) : Domain :=
  WithLp.toLp 2 (fun i => testDerivative χ x i)

/-- The actual cutoff field, defined on all Euclidean space. -/
def cutoffValue (χ : Domain → ℝ) (q : Domain → MatrixFiber rank) (x : Domain) :
    MatrixFiber rank := χ x • q x

/-- The full weak product-rule gradient, in the Euclidean coefficient norm. -/
def cutoffGradient (χ : Domain → ℝ) (q : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun i => testDerivative χ x i • q x + χ x • D x i)

@[simp] theorem cutoffGradient_apply (χ : Domain → ℝ) (q : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) (x : Domain) (i : Fin 4) :
    cutoffGradient χ q D x i = testDerivative χ x i • q x + χ x • D x i := rfl

theorem continuous_scalarGradient {χ : Domain → ℝ} (hχ : ContDiff ℝ 1 χ) :
    Continuous (scalarGradient χ) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (hχ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_scalarGradient {χ : Domain → ℝ} (hsχ : HasCompactSupport χ) :
    HasCompactSupport (scalarGradient χ) := by
  exact (hsχ.fderiv ℝ).comp_left
    (g := fun L : Domain →L[ℝ] ℝ =>
      WithLp.toLp 2 (fun i : Fin 4 => L (EuclideanSpace.single i 1))) (by
        ext i
        rfl)

/-- A genuine compact C1 cutoff supplies a nonnegative finite derivative
bound. The bound is constructed, rather than supplied by an application. -/
theorem exists_scalarGradient_bound {χ : Domain → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hsχ : HasCompactSupport χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖scalarGradient χ x‖ ≤ L := by
  obtain ⟨L, hL⟩ := (continuous_scalarGradient hχ).bounded_above_of_compact_support
    (hasCompactSupport_scalarGradient hsχ)
  exact ⟨L, (norm_nonneg (scalarGradient χ 0)).trans (hL 0), hL⟩

theorem cutoffValue_eq_zero_of_notMem {χ : Domain → ℝ} {q : Domain → MatrixFiber rank}
    {x : Domain} (hx : x ∉ tsupport χ) : cutoffValue χ q x = 0 := by
  simp only [cutoffValue, image_eq_zero_of_notMem_tsupport hx, zero_smul]

theorem cutoffGradient_eq_zero_of_notMem {χ : Domain → ℝ}
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    {x : Domain} (hx : x ∉ tsupport χ) : cutoffGradient χ q D x = 0 := by
  ext i
  simp only [cutoffGradient_apply, testDerivative, fderiv_of_notMem_tsupport ℝ hx,
    zero_apply, image_eq_zero_of_notMem_tsupport hx,
    zero_smul, add_zero, PiLp.zero_apply]

theorem support_cutoffValue_subset (χ : Domain → ℝ) (q : Domain → MatrixFiber rank) :
    Function.support (cutoffValue χ q) ⊆ tsupport χ := by
  intro x hx
  by_contra hn
  exact hx (cutoffValue_eq_zero_of_notMem hn)

theorem support_cutoffGradient_subset (χ : Domain → ℝ) (q : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) :
    Function.support (cutoffGradient χ q D) ⊆ tsupport χ := by
  intro x hx
  by_contra hn
  exact hx (cutoffGradient_eq_zero_of_notMem hn)

/-- The compact-group pointwise bound transfers to the global cutoff
field, although no bound is assumed for the original representative
outside U. -/
theorem cutoffValue_ae_norm_le {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} {K : ℝ} (hK : 0 ≤ K)
    (hqbound : ∀ᵐ x ∂domainMeasure U, ‖q x‖ ≤ K)
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1) :
    ∀ᵐ x ∂volume, ‖cutoffValue χ q x‖ ≤ K := by
  have hb : ∀ᵐ x ∂volume, x ∈ U → ‖q x‖ ≤ K := (ae_restrict_iff' hU).mp hqbound
  filter_upwards [hb] with x hx
  by_cases hxu : x ∈ U
  · change ‖χ x • q x‖ ≤ K
    rw [norm_smul]
    exact ((mul_le_mul_of_nonneg_right (hχbound x hxu) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (hx hxu)
  · rw [cutoffValue_eq_zero_of_notMem (fun ht => hxu (hχU ht)), norm_zero]
    exact hK

theorem testDerivative_mul {χ φ : Domain → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : Domain) (i : Fin 4) :
    testDerivative (fun y => χ y * φ y) x i =
      χ x * testDerivative φ x i + φ x * testDerivative χ x i := by
  unfold testDerivative
  rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- Testing with χφ proves the global weak product rule. The original
weak equation is used only inside U. -/
theorem weakGradient_cutoff {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
    {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hweak : WeakGradient U q D) :
    WeakGradient univ (cutoffValue χ q) (cutoffGradient χ q D) := by
  intro φ hφ hsφ _hu i
  have hcφ : Continuous (fun x => testDerivative φ x i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcχ : Continuous (fun x => testDerivative χ x i) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hiA : Integrable (fun x => (χ x * testDerivative φ x i) • q x) (domainMeasure U) :=
    (hq.integrable (by norm_num)).smul_of_top_right
      ((hχ.continuous.mul hcφ).memLp_top_of_hasCompactSupport hsχ.mul_right _)
  have hiB : Integrable (fun x => (φ x * testDerivative χ x i) • q x) (domainMeasure U) :=
    (hq.integrable (by norm_num)).smul_of_top_right
      ((hφ.continuous.mul hcχ).memLp_top_of_hasCompactSupport hsφ.mul_right _)
  have hDi : MemLp (fun x => D x i) 2 (domainMeasure U) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' hD
  have hiC : Integrable (fun x => (χ x * φ x) • D x i) (domainMeasure U) :=
    (hDi.integrable (by norm_num)).smul_of_top_right
      ((hχ.continuous.mul hφ.continuous).memLp_top_of_hasCompactSupport hsχ.mul_right _)
  have ht := (hweak (fun x => χ x * φ x) (hχ.mul hφ) hsχ.mul_right
    (tsupport_mul_subset_left.trans hχU) i).2.2
  simp only [testDerivative_mul hχ hφ, add_smul, integral_add hiA hiB] at ht
  have he1 : (fun x => testDerivative φ x i • cutoffValue χ q x) =
      (fun x => (χ x * testDerivative φ x i) • q x) := by
    funext x
    simp only [cutoffValue, smul_smul, mul_comm]
  have he2 : (fun x => φ x • cutoffGradient χ q D x i) =
      (fun x => (φ x * testDerivative χ x i) • q x + (χ x * φ x) • D x i) := by
    funext x
    simp only [cutoffGradient_apply, smul_add, smul_smul, mul_comm]
  have hi1 : IntegrableOn (fun x => testDerivative φ x i • cutoffValue χ q x) U := by
    rw [he1]
    exact hiA
  have hi2 : IntegrableOn (fun x => φ x • cutoffGradient χ q D x i) U := by
    rw [he2]
    exact hiB.add hiC
  have hz1 : ∀ x, x ∉ U → testDerivative φ x i • cutoffValue χ q x = 0 := by
    intro x hx
    rw [cutoffValue_eq_zero_of_notMem (fun ht => hx (hχU ht)), smul_zero]
  have hz2 : ∀ x, x ∉ U → φ x • cutoffGradient χ q D x i = 0 := by
    intro x hx
    rw [cutoffGradient_eq_zero_of_notMem (fun ht => hx (hχU ht)), PiLp.zero_apply, smul_zero]
  simp only [domainMeasure, Measure.restrict_univ]
  refine ⟨hi1.integrable_of_forall_notMem_eq_zero hz1,
    hi2.integrable_of_forall_notMem_eq_zero hz2, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz2, he1, he2]
  change (∫ x, (χ x * testDerivative φ x i) • q x ∂domainMeasure U) =
    -(∫ x, (φ x * testDerivative χ x i) • q x + (χ x * φ x) • D x i ∂domainMeasure U)
  rw [integral_add hiB hiC]
  rw [eq_neg_iff_add_eq_zero, ← add_assoc, ht, neg_add_cancel]

/-- Scalar covector tensor matrix, with the genuine Euclidean sum norm. -/
def tensor (d : Domain) (q : MatrixFiber rank) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun i => d i • q)

theorem norm_tensor (d : Domain) (q : MatrixFiber rank) :
    ‖tensor d q‖ = ‖d‖ * ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [PiLp.norm_sq_eq_of_L2, tensor, PiLp.toLp_apply, norm_smul,
    mul_pow, Finset.sum_mul]

theorem continuous_tensor : Continuous (fun p : Domain × MatrixFiber rank => tensor p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).continuous.comp
    continuous_fst).smul continuous_snd

theorem cutoffGradient_eq (χ : Domain → ℝ) (q : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) (x : Domain) :
    cutoffGradient χ q D x = tensor (scalarGradient χ x) (q x) + χ x • D x := by
  ext i
  rfl

theorem norm_cutoffGradient_le (χ : Domain → ℝ) (q : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) (x : Domain) :
    ‖cutoffGradient χ q D x‖ ≤ ‖scalarGradient χ x‖ * ‖q x‖ + ‖χ x‖ * ‖D x‖ := by
  rw [cutoffGradient_eq]
  exact (norm_add_le _ _).trans_eq (by rw [norm_tensor, norm_smul])

private theorem memLp_global_of_support {E : Type*} [NormedAddCommGroup E]
    {U : Set Domain} (hU : MeasurableSet U) {f : Domain → E}
    (hf : MemLp f 2 (domainMeasure U)) (hs : Function.support f ⊆ U) :
    MemLp f 2 volume := by
  have h := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hf
  rwa [Set.indicator_eq_self.mpr hs] at h

/-- Global L2 membership of the cutoff value, without extending a weak
derivative across the boundary. -/
theorem cutoffValue_memLp {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : Continuous χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1) :
    MemLp (cutoffValue χ q) 2 volume := by
  apply memLp_global_of_support hU _ ((support_cutoffValue_subset χ q).trans hχU)
  apply hq.norm.mono' (hχ.aestronglyMeasurable.smul hq.aestronglyMeasurable)
  filter_upwards [self_mem_ae_restrict hU] with x hx
  change ‖χ x • q x‖ ≤ ‖q x‖
  rw [norm_smul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχbound x hx) (norm_nonneg _)

theorem tensorGradient_memLp_restrict {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ 1 χ)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 (domainMeasure U))
    {L : ℝ} (_hL : 0 ≤ L) (hdχbound : ∀ x ∈ U, ‖scalarGradient χ x‖ ≤ L) :
    MemLp (fun x => tensor (scalarGradient χ x) (q x)) 2 (domainMeasure U) := by
  have hm := continuous_tensor.comp_aestronglyMeasurable
    ((continuous_scalarGradient hχ).aestronglyMeasurable.prodMk hq.aestronglyMeasurable)
  apply (hq.norm.const_mul L).mono' hm
  filter_upwards [self_mem_ae_restrict hU] with x hx
  rw [norm_tensor]
  exact mul_le_mul_of_nonneg_right (hdχbound x hx) (norm_nonneg _)

/-- Global L2 membership of the full cutoff gradient. -/
theorem cutoffGradient_memLp {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ 1 χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hdχbound : ∀ x ∈ U, ‖scalarGradient χ x‖ ≤ L) :
    MemLp (cutoffGradient χ q D) 2 volume := by
  apply memLp_global_of_support hU _ ((support_cutoffGradient_subset χ q D).trans hχU)
  have hm : MemLp (fun x => χ x • D x) 2 (domainMeasure U) := by
    apply hD.norm.mono' (hχ.continuous.aestronglyMeasurable.smul hD.aestronglyMeasurable)
    filter_upwards [self_mem_ae_restrict hU] with x hx
    change ‖χ x • D x‖ ≤ ‖D x‖
    rw [norm_smul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχbound x hx) (norm_nonneg _)
  have heq : cutoffGradient χ q D =
      (fun x => tensor (scalarGradient χ x) (q x)) + (fun x => χ x • D x) :=
    funext (cutoffGradient_eq χ q D)
  rw [heq]
  exact (tensorGradient_memLp_restrict hU hχ hq hL hdχbound).add hm

/-- The constructed global L2 value class. -/
def cutoffValueLp {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : Continuous χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  (cutoffValue_memLp hU hχ hχU hq hχbound).toLp (cutoffValue χ q)

/-- The constructed global L2 gradient class. -/
def cutoffGradientLp {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ 1 χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hdχbound : ∀ x ∈ U, ‖scalarGradient χ x‖ ≤ L) :
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  (cutoffGradient_memLp hU hχ hχU hq hD hχbound hL hdχbound).toLp (cutoffGradient χ q D)

theorem cutoffValueLp_ae {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : Continuous χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1) :
    cutoffValueLp hU hχ hχU hq hχbound =ᵐ[volume] cutoffValue χ q :=
  MemLp.coeFn_toLp _

theorem cutoffGradientLp_ae {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ 1 χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hdχbound : ∀ x ∈ U, ‖scalarGradient χ x‖ ≤ L) :
    cutoffGradientLp hU hχ hχU hq hD hχbound hL hdχbound =ᵐ[volume] cutoffGradient χ q D :=
  MemLp.coeFn_toLp _

/-- The cutoff value has no greater global L2 seminorm than the original
field on U. The measures on the two sides are deliberately different. -/
theorem eLpNorm_cutoffValue_le {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : Continuous χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1) :
    eLpNorm (cutoffValue χ q) 2 volume ≤ eLpNorm q 2 (domainMeasure U) := by
  have hm := (cutoffValue_memLp hU hχ hχU hq hχbound).aestronglyMeasurable
  rw [← eLpNorm_restrict_eq_of_support_subset
    hm ((support_cutoffValue_subset χ q).trans hχU)]
  apply eLpNorm_mono_ae hm.restrict
  filter_upwards [self_mem_ae_restrict hU] with x hx
  change ‖χ x • q x‖ ≤ ‖q x‖
  rw [norm_smul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχbound x hx) (norm_nonneg _)

/-- Quantitative global L2 product rule, including the necessary
lower-order term coming from the derivative of the cutoff. -/
theorem eLpNorm_cutoffGradient_le {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ 1 χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hdχbound : ∀ x ∈ U, ‖scalarGradient χ x‖ ≤ L) :
    eLpNorm (cutoffGradient χ q D) 2 volume ≤
      ENNReal.ofReal L * eLpNorm q 2 (domainMeasure U) + eLpNorm D 2 (domainMeasure U) := by
  have ht := tensorGradient_memLp_restrict hU hχ hq hL hdχbound
  have hm : AEStronglyMeasurable (fun x => χ x • D x) (domainMeasure U) :=
    hχ.continuous.aestronglyMeasurable.smul hD.aestronglyMeasurable
  have hb1 : eLpNorm (fun x => tensor (scalarGradient χ x) (q x)) 2 (domainMeasure U) ≤
      ENNReal.ofReal L * eLpNorm q 2 (domainMeasure U) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ht.aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict hU] with x hx
    rw [norm_tensor]
    exact mul_le_mul_of_nonneg_right (hdχbound x hx) (norm_nonneg _)
  have hb2 : eLpNorm (fun x => χ x • D x) 2 (domainMeasure U) ≤
      eLpNorm D 2 (domainMeasure U) := by
    apply eLpNorm_mono_ae hm
    filter_upwards [self_mem_ae_restrict hU] with x hx
    rw [norm_smul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχbound x hx) (norm_nonneg _)
  rw [← eLpNorm_restrict_eq_of_support_subset
    (cutoffGradient_memLp hU hχ hχU hq hD hχbound hL hdχbound).aestronglyMeasurable
    ((support_cutoffGradient_subset χ q D).trans hχU)]
  change eLpNorm (cutoffGradient χ q D) 2 (domainMeasure U) ≤ _
  have heq : cutoffGradient χ q D =
      (fun x => tensor (scalarGradient χ x) (q x)) + (fun x => χ x • D x) :=
    funext (cutoffGradient_eq χ q D)
  rw [heq]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hb1 hb2)

theorem norm_cutoffValueLp_le {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : Continuous χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1) :
    ‖cutoffValueLp hU hχ hχU hq hχbound‖ ≤ ‖hq.toLp q‖ := by
  rw [cutoffValueLp, Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hq.eLpNorm_lt_top.ne (eLpNorm_cutoffValue_le hU hχ hχU hq hχbound)

theorem norm_cutoffGradientLp_le {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ 1 χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hdχbound : ∀ x ∈ U, ‖scalarGradient χ x‖ ≤ L) :
    ‖cutoffGradientLp hU hχ hχU hq hD hχbound hL hdχbound‖ ≤
      L * ‖hq.toLp q‖ + ‖hD.toLp D‖ := by
  rw [cutoffGradientLp, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp]
  have hfin : ENNReal.ofReal L * eLpNorm q 2 (domainMeasure U) +
      eLpNorm D 2 (domainMeasure U) ≠ (⊤ : ℝ≥0∞) := by
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.eLpNorm_lt_top.ne, hD.eLpNorm_lt_top.ne⟩
  have h := ENNReal.toReal_mono hfin
    (eLpNorm_cutoffGradient_le hU hχ hχU hq hD hχbound hL hdχbound)
  simpa only [ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.eLpNorm_lt_top.ne) hD.eLpNorm_lt_top.ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] using h

/-- The constructed global L2 classes have exactly the proved global weak
gradient. No representative-wise derivative identity is an extra premise. -/
theorem weakGradient_cutoffLp {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
    (hU : MeasurableSet U) {χ : Domain → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hweak : WeakGradient U q D) (hχbound : ∀ x ∈ U, ‖χ x‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hdχbound : ∀ x ∈ U, ‖scalarGradient χ x‖ ≤ L) :
    WeakGradient univ (cutoffValueLp hU hχ.continuous hχU hq hχbound)
      (cutoffGradientLp hU (hχ.of_le (by simp)) hχU hq hD hχbound hL hdχbound) := by
  apply SmoothWeakGradient.weakGradient_congr
    (weakGradient_cutoff hχ hsχ hχU hq hD hweak)
  · simpa only [domainMeasure, Measure.restrict_univ] using
      (cutoffValueLp_ae hU hχ.continuous hχU hq hχbound).symm
  · simpa only [domainMeasure, Measure.restrict_univ] using
      (cutoffGradientLp_ae hU (hχ.of_le (by simp)) hχU hq hD hχbound hL hdχbound).symm

end
end YangMillsUniqueness.Spatial.WeakCutoff
