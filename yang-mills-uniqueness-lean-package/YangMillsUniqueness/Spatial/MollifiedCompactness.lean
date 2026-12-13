import YangMillsUniqueness.Spatial.LpMollification
import YangMillsUniqueness.Spatial.BallPoincare
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compactness of fixed smooth averages

The compactness conclusion is derived for the actual L2 averaging operator,
from a common compact spatial support and an L2 bound on the original
fields. In particular no pointwise bound or compactness of those fields is
assumed. The proof uses the smooth kernel's uniform value and Lipschitz
bounds, Arzela--Ascoli on a fixed enlarged ball, and an actual global L2
comparison through the common support.
-/

namespace YangMillsUniqueness.Spatial.MollifiedCompactness
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment WeakDerivativeConvolution LpMollification
open scoped Topology ENNReal NNReal BoundedContinuousFunction ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem integrable_of_support (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (x₀ : Domain) (R : ℝ)
    (hs : ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → q x = 0) : Integrable q volume := by
  have hi : IntegrableOn q (closedBall x₀ R) :=
    integrableOn_Lp_of_measure_ne_top q (by norm_num) (isCompact_closedBall x₀ R).measure_lt_top.ne
  have heq : (closedBall x₀ R).indicator q =ᵐ[volume] q := by
    filter_upwards [hs] with x hx
    by_cases hmem : x ∈ closedBall x₀ R
    · simp only [indicator_of_mem hmem]
    · simp only [indicator_of_notMem hmem, hx hmem]
  exact (hi.integrable_indicator measurableSet_closedBall).congr heq

/-- A fixed compact support and an L2 bound give a genuine global L1 bound. -/
theorem integral_norm_le_of_support
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (x₀ : Domain) (R : ℝ) {B : ℝ} (hB : 0 ≤ B) (hq : ‖q‖ ≤ B)
    (hs : ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → q x = 0) :
    (∫ x, ‖q x‖) ≤ Real.sqrt (volume.real (closedBall x₀ R) * B ^ 2) := by
  letI : IsFiniteMeasure (volume.restrict (closedBall x₀ R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall x₀ R).measure_lt_top.ne
  have heq : (∫ x, ‖q x‖) = ∫ x in closedBall x₀ R, ‖q x‖ := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hs] with x hx
    intro hm
    rw [hx hm, norm_zero]
  have hq2 : MemLp q 2 (volume.restrict (closedBall x₀ R)) :=
    (Lp.memLp q).restrict _
  have hc := BallPoincare.sq_integral_norm_le hq2
  have hnorm : (∫ x, ‖q x‖ ^ 2) = ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hsub : (∫ x in closedBall x₀ R, ‖q x‖ ^ 2) ≤ ‖q‖ ^ 2 := by
    rw [← hnorm]
    exact setIntegral_le_integral (Lp.memLp q |>.integrable_norm_pow (by norm_num))
      (Eventually.of_forall (fun _ => sq_nonneg _))
  apply Real.le_sqrt_of_sq_le
  rw [heq]
  have hvol : (volume.restrict (closedBall x₀ R)).real univ = volume.real (closedBall x₀ R) := by
    simp
  rw [hvol] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left
    (hsub.trans ((sq_le_sq₀ (norm_nonneg q) hB).mpr hq)) ENNReal.toReal_nonneg)

private theorem smooth_integrable (φ : ContDiffBump (0 : Domain))
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) (x : Domain) :
    Integrable (fun y => φ.normed volume (x - y) • q y) volume :=
  φ.hasCompactSupport_normed.convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
    ((Lp.memLp q).locallyIntegrable (by norm_num)) φ.continuous_normed x

/-- Kernel bounds give uniform value bounds for the genuine smooth representative. -/
theorem norm_smooth_le (φ : ContDiffBump (0 : Domain))
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hq : Integrable q volume) {K : ℝ} (hK : ∀ x, ‖φ.normed volume x‖ ≤ K) (x : Domain) :
    ‖smooth (φ.normed volume) q x‖ ≤ K * ∫ y, ‖q y‖ := by
  rw [smooth_apply, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hq.norm.const_mul K)
  exact Eventually.of_forall fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hK (x - y)) (norm_nonneg _)

/-- A fixed smooth kernel gives a common spatial Lipschitz estimate. -/
theorem norm_smooth_sub_le (φ : ContDiffBump (0 : Domain))
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hq : Integrable q volume) {L : ℝ≥0} (hL : LipschitzWith L (φ.normed volume))
    (x z : Domain) :
    ‖smooth (φ.normed volume) q x - smooth (φ.normed volume) q z‖ ≤
      (L : ℝ) * dist x z * ∫ y, ‖q y‖ := by
  rw [smooth_apply, smooth_apply, ← integral_sub (smooth_integrable φ q x)
    (smooth_integrable φ q z), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hq.norm.const_mul _)
  refine Eventually.of_forall fun y => ?_
  rw [← sub_smul, norm_smul]
  have h := hL.dist_le_mul (x - y) (z - y)
  have hd : dist (x - y) (z - y) = dist x z := by
    simp only [dist_eq_norm]
    congr 1
    abel
  rw [hd, dist_eq_norm] at h
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The actual smooth representative has support in the explicitly enlarged ball. -/
theorem smooth_eq_zero_outside (φ : ContDiffBump (0 : Domain))
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (x₀ : Domain) (R : ℝ)
    (hs : ∀ᵐ y ∂volume, y ∉ closedBall x₀ R → q y = 0)
    {x : Domain} (hx : x ∉ closedBall x₀ (R + φ.rOut)) :
    smooth (φ.normed volume) q x = 0 := by
  rw [smooth_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [hs] with y hy
  change φ.normed volume (x - y) • q y = 0
  by_cases hym : y ∈ closedBall x₀ R
  · have hxy : φ.rOut < dist x y := by
      have hx' : R + φ.rOut < dist x x₀ := lt_of_not_ge (fun h => hx (mem_closedBall.mpr h))
      have hy' := mem_closedBall.mp hym
      linarith [dist_triangle x y x₀]
    have hk : φ.normed volume (x - y) = 0 := by
      by_contra hk
      have hm : x - y ∈ Function.support (φ.normed volume) := hk
      rw [φ.support_normed_eq] at hm
      have hm' := mem_ball.mp hm
      simp only [dist_eq_norm, sub_zero] at hm'
      rw [dist_eq_norm] at hxy
      linarith
    rw [hk, zero_smul]
  · rw [hy hym, smul_zero]

/-- Smooth representatives of the actual averaging classes. -/
theorem average_ae_smooth (φ : ContDiffBump (0 : Domain))
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    average φ q =ᵐ[volume] smooth (φ.normed volume) q := by
  rw [smooth_eq_convolution]
  exact average_ae_pointwise φ q

/-- A finite-dimensional compact restriction of the actual smooth field. -/
def restrictedSmooth (φ : ContDiffBump (0 : Domain))
    (x₀ : Domain) (R : ℝ) (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    (closedBall x₀ (R + φ.rOut)) →ᵇ MatrixFiber rank := by
  letI : CompactSpace (closedBall x₀ (R + φ.rOut)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ (R + φ.rOut))
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x => smooth (φ.normed volume) q x,
      ((contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed
        ((Lp.memLp q).locallyIntegrable (by norm_num))).continuous).comp continuous_subtype_val⟩

@[simp] theorem restrictedSmooth_apply (φ : ContDiffBump (0 : Domain))
    (x₀ : Domain) (R : ℝ) (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (x : closedBall x₀ (R + φ.rOut)) :
    restrictedSmooth φ x₀ R q x = smooth (φ.normed volume) q x := rfl

private theorem totallyBounded_range_transfer {I A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : I → A) (g : I → B) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, dist (g i) (g j) ≤ C * dist (f i) (f j))
    (hf : TotallyBounded (range f)) : TotallyBounded (range g) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have hden : 0 < C + 1 := by linarith
  obtain ⟨t, htf, ht, hcover⟩ := Metric.finite_approx_of_totallyBounded hf
    (ε / (C + 1)) (div_pos hε hden)
  letI : Fintype t := ht.fintype
  let pick : t → I := fun y => Classical.choose (htf y.property)
  have hpick (y : t) : f (pick y) = y := Classical.choose_spec (htf y.property)
  refine ⟨range (fun y : t => g (pick y)), finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨y, hy, hiy⟩ := mem_iUnion₂.mp (hcover (mem_range_self i))
  refine mem_iUnion₂.mpr ⟨g (pick ⟨y, hy⟩), mem_range_self (f := fun y : t => g (pick y)) (⟨y, hy⟩ : t), ?_⟩
  rw [mem_ball] at hiy ⊢
  have hdist := h i (pick ⟨y, hy⟩)
  rw [hpick] at hdist
  have hmul : (C + 1) * dist (f i) y < ε := by
    have hh := (lt_div_iff₀ hden).mp hiy
    nlinarith
  have hnonneg := dist_nonneg (x := f i) (y := y)
  linarith

/-- A common support transfers the uniform distance on the enlarged ball
to the actual global spatial L2 distance. -/
theorem dist_average_le_restricted (φ : ContDiffBump (0 : Domain))
    (x₀ : Domain) (R : ℝ)
    (q p : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hq : ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → q x = 0)
    (hp : ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → p x = 0) :
    dist (average φ q) (average φ p) ≤
      dist (restrictedSmooth φ x₀ R q) (restrictedSmooth φ x₀ R p) *
      ‖indicatorConstLp (μ := (volume : Measure Domain)) 2 measurableSet_closedBall
        (isCompact_closedBall x₀ (R + φ.rOut)).measure_lt_top.ne (1 : ℝ)‖ := by
  rw [dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (average φ q) (average φ p),
    average_ae_smooth φ q, average_ae_smooth φ p,
    indicatorConstLp_coeFn (μ := (volume : Measure Domain)) (p := (2 : ℝ≥0∞)) (hs := measurableSet_closedBall)
      (hμs := (isCompact_closedBall x₀ (R + φ.rOut)).measure_lt_top.ne) (c := (1 : ℝ))]
      with x hsub hqx hpx hi
  rw [hsub, Pi.sub_apply, hqx, hpx, hi]
  by_cases hx : x ∈ closedBall x₀ (R + φ.rOut)
  · rw [indicator_of_mem hx, norm_one, mul_one, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f := restrictedSmooth φ x₀ R q) (g := restrictedSmooth φ x₀ R p) ⟨x, hx⟩
  · rw [indicator_of_notMem hx, norm_zero, mul_zero,
      smooth_eq_zero_outside φ q x₀ R hq hx,
      smooth_eq_zero_outside φ p x₀ R hp hx, sub_self, norm_zero]

/-- Fixed smooth averaging maps every L2-bounded family with common compact
support to an actually totally bounded family in global L2. -/
theorem totallyBounded_average_image (φ : ContDiffBump (0 : Domain))
    (x₀ : Domain) (R : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (S : Set (Lp (MatrixFiber rank) 2 (volume : Measure Domain)))
    (hbound : ∀ q ∈ S, ‖q‖ ≤ B)
    (hsupport : ∀ q ∈ S, ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → q x = 0) :
    TotallyBounded (average φ '' S) := by
  letI : CompactSpace (closedBall x₀ (R + φ.rOut)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ (R + φ.rOut))
  obtain ⟨K, hK⟩ := (φ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
    (φ.continuous_normed (μ := volume))
  let K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hkernel (x : Domain) : ‖φ.normed volume x‖ ≤ K' := (hK x).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport_normed (μ := volume)) (φ.contDiff_normed (μ := volume) (n := 1)) (by simp)
  let M := Real.sqrt (volume.real (closedBall x₀ R) * B ^ 2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let F : S → (closedBall x₀ (R + φ.rOut)) →ᵇ MatrixFiber rank :=
    fun q => restrictedSmooth φ x₀ R q.val
  have hL1 (q : S) : (∫ x, ‖q.val x‖) ≤ M :=
    integral_norm_le_of_support q.val x₀ R hB (hbound q.val q.property)
      (hsupport q.val q.property)
  have hqi (q : S) : Integrable q.val volume :=
    integrable_of_support q.val x₀ R (hsupport q.val q.property)
  have hvalues : ∀ (f : (closedBall x₀ (R + φ.rOut)) →ᵇ MatrixFiber rank)
      (x : closedBall x₀ (R + φ.rOut)), f ∈ range F → f x ∈ closedBall 0 (K' * M) := by
    rintro f x ⟨q, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact (norm_smooth_le φ q.val (hqi q) hkernel x).trans
      (mul_le_mul_of_nonneg_left (hL1 q) hK')
  have hdist (q : S) (x y : closedBall x₀ (R + φ.rOut)) :
      dist (F q x) (F q y) ≤ ((L : ℝ) * M) * dist x y := by
    rw [dist_eq_norm]
    have hh := norm_smooth_sub_le φ q.val (hqi q) hL x y
    have hmul := mul_le_mul_of_nonneg_left (hL1 q)
      (mul_nonneg L.coe_nonneg (dist_nonneg (x := (x : Domain)) (y := (y : Domain))))
    change _ ≤ ((L : ℝ) * M) * dist (x : Domain) (y : Domain)
    calc
      _ ≤ (L : ℝ) * dist (x : Domain) (y : Domain) * M := hh.trans hmul
      _ = _ := by ring
  have hequi : Equicontinuous ((↑) : range F → (closedBall x₀ (R + φ.rOut)) → MatrixFiber rank) := by
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_of_continuity_modulus
      (fun d : ℝ => ((L : ℝ) * M) * d)
      (by simpa only [id_eq, mul_zero] using ((tendsto_id : Tendsto (fun d : ℝ => d) (𝓝 0) (𝓝 0)).const_mul ((L : ℝ) * M)))
    intro x y f
    obtain ⟨q, hq⟩ := f.property
    simpa only [← hq] using hdist q x y
  have hcompact : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall 0 (K' * M))
      (isCompact_closedBall _ _) (range F) hvalues hequi
  let I : Lp ℝ 2 (volume : Measure Domain) := indicatorConstLp (μ := (volume : Measure Domain)) 2 measurableSet_closedBall
    (isCompact_closedBall x₀ (R + φ.rOut)).measure_lt_top.ne 1
  have htb : TotallyBounded (range (fun q : S => average φ q.val)) :=
    totallyBounded_range_transfer F (fun q : S => average φ q.val) (norm_nonneg I)
      (fun q p => by
        simpa only [mul_comm] using dist_average_le_restricted φ x₀ R q.val p.val
          (hsupport q.val q.property) (hsupport p.val p.property))
      (hcompact.totallyBounded.subset subset_closure)
  convert htb using 1
  ext q
  simp only [mem_image, mem_range, Subtype.exists, exists_prop]

/-- Since spatial L2 is complete, the fixed-bump image has compact closure. -/
theorem isCompact_closure_average_image (φ : ContDiffBump (0 : Domain))
    (x₀ : Domain) (R : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (S : Set (Lp (MatrixFiber rank) 2 (volume : Measure Domain)))
    (hbound : ∀ q ∈ S, ‖q‖ ≤ B)
    (hsupport : ∀ q ∈ S, ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → q x = 0) :
    IsCompact (closure (average φ '' S)) :=
  (totallyBounded_average_image φ x₀ R hB S hbound hsupport).closure.isCompact_of_isClosed
    isClosed_closure

end
end YangMillsUniqueness.Spatial.MollifiedCompactness
