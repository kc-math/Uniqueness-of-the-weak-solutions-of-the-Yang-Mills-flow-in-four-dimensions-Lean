import YangMillsUniqueness.Spatial.LpMollification
import YangMillsUniqueness.Spatial.BallPoincare

/-!
# Quantitative translation and mollification for actual weak Sobolev fields

The smooth translation estimate follows from the genuine segment derivative,
Cauchy--Schwarz along the unit interval, and Fubini with Haar translation
invariance. Constructed global smooth approximation then proves the estimate
for every global L2 weak Sobolev pair. Averaging it gives a uniform
mollification error proportional to the support radius and gradient norm.
No translation estimate, compactness premise, or critical embedding is assumed.
-/

namespace YangMillsUniqueness.Spatial.WeakTranslationEstimate

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment BallPoincare LpMollification
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩

variable {rank : ℕ}

/-- The directional derivative is bounded by the full Euclidean/Frobenius
coordinate gradient, with the actual displacement length as constant. -/
theorem norm_directional_sq_le (f : Domain → MatrixFiber rank) (x h : Domain) :
    ‖fderiv ℝ f x h‖ ^ 2 ≤ ‖h‖ ^ 2 * ‖coordinateGradient f x‖ ^ 2 := by
  calc
    _ ≤ (‖fderiv ℝ f x‖ * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ f x).le_opNorm h) 2
    _ = ‖h‖ ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fderiv_norm_sq_le_coordinateGradient f x) (sq_nonneg _)

/-- Actual segment FTC and one-dimensional Cauchy--Schwarz. -/
theorem smooth_segment_bound {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f)
    (x h : Domain) :
    ‖f (x + h) - f x‖ ^ 2 ≤
      ‖h‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖coordinateGradient f (x + t • h)‖ ^ 2 := by
  have hp : Continuous (fun t : ℝ => x + t • h) := continuous_const.add
    (continuous_id.smul continuous_const)
  have hv : Continuous (fun t : ℝ => fderiv ℝ f (x + t • h) h) :=
    ((hf.continuous_fderiv (by simp)).comp hp).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (x + t • h))
      (fderiv ℝ f (x + t • h) h) t := by
    have hpath : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      simpa only [Pi.add_def, id_eq, zero_add, one_smul] using
        (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const h)
    exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hpath
  have hb := norm_sub_sq_le_of_hasDerivAt (by norm_num : (0 : ℝ) ≤ 1)
    hv.continuousOn (fun t _ => hd t)
  simp only [zero_smul, one_smul, add_zero, sub_zero, one_mul] at hb
  refine hb.trans ?_
  rw [← integral_const_mul]
  apply integral_mono
  · exact (hv.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hc : Continuous (fun t : ℝ => ‖coordinateGradient f (x + t • h)‖ ^ 2) :=
      (((continuous_coordinateGradient hf).comp hp).norm.pow 2)
    exact (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  · exact fun t => norm_directional_sq_le f (x + t • h) h

private theorem norm_sq_of_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : Lp V 2 (volume : Measure Domain)) {f : Domain → V} (hf : q =ᵐ[volume] f) :
    ‖q‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]

/-- Smooth representative translation estimate in the exact global L2
spaces. The only representatives of the gradient are the actual fderiv
coordinates; the estimate itself is derived by integration. -/
theorem smooth_norm_translate_sub_le
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    {f : Domain → MatrixFiber rank} (hf : ContDiff ℝ 1 f)
    (hq : q =ᵐ[volume] f) (hD : D =ᵐ[volume] coordinateGradient f) (h : Domain) :
    ‖translate q h - q‖ ≤ ‖h‖ * ‖D‖ := by
  let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let g : Domain → ℝ := fun x => ‖coordinateGradient f x‖ ^ 2
  have hg : Integrable g volume :=
    ((Lp.memLp D).ae_eq hD).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hgc : Continuous g := (continuous_coordinateGradient hf).norm.pow 2
  have hGm : AEStronglyMeasurable (fun p : Domain × ℝ => g (p.1 + p.2 • h))
      (volume.prod τ) :=
    (hgc.comp (continuous_fst.add (continuous_snd.smul continuous_const))).aestronglyMeasurable
  have hG : Integrable (fun p : Domain × ℝ => g (p.1 + p.2 • h)) (volume.prod τ) := by
    apply (integrable_prod_iff' hGm).mpr
    refine ⟨Eventually.of_forall (fun t => hg.comp_add_right (t • h)), ?_⟩
    have heq : (fun t : ℝ => ∫ x, ‖g (x + t • h)‖) = fun _ => ∫ x, ‖g x‖ := by
      funext t
      exact integral_add_right_eq_self (fun x => ‖g x‖) (t • h)
    rw [heq]
    exact integrable_const _
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hq
  have hrep : translate q h - q =ᵐ[volume] fun x => f (x + h) - f x := by
    filter_upwards [Lp.coeFn_sub (translate q h) q, translate_ae q h, hshift, hq]
      with x hsub htrans hsf hx
    simp only [hsub, Pi.sub_apply, htrans, hx, add_comm h x, hsf]
  have hfi : Integrable (fun x => ‖f (x + h) - f x‖ ^ 2) volume :=
    ((Lp.memLp (translate q h - q)).ae_eq hrep).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hbound : (∫ x, ‖f (x + h) - f x‖ ^ 2) ≤ ‖h‖ ^ 2 * ∫ x, g x := by
    calc
      _ ≤ ∫ x, ‖h‖ ^ 2 * ∫ t, g (x + t • h) ∂τ :=
        integral_mono hfi (hG.integral_prod_left.const_mul _) (fun x => smooth_segment_bound hf x h)
      _ = ‖h‖ ^ 2 * ∫ t, (∫ x, g (x + t • h)) ∂τ := by
        rw [integral_const_mul, integral_integral_swap hG]
      _ = _ := by
        simp only [integral_add_right_eq_self]
        simp [τ, measureReal_def, Real.volume_Ioc]
  dsimp only [g] at hbound
  rw [← norm_sq_of_ae _ hrep, ← norm_sq_of_ae _ hD] at hbound
  nlinarith [norm_nonneg (translate q h - q), norm_nonneg D, norm_nonneg h,
    mul_nonneg (norm_nonneg h) (norm_nonneg D)]

/-- Actual weak W1,2 translation inequality, obtained by passing the
proved smooth inequality through constructed smooth approximation. -/
theorem norm_translate_sub_le
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient univ q D) (h : Domain) :
    ‖translate q h - q‖ ≤ ‖h‖ * ‖D‖ := by
  obtain ⟨f, qₙ, Dₙ, hf, hq, hD, hqlim, hDlim⟩ :=
    exists_global_smooth_approximation q D hweak
  have hDc (n : ℕ) : Dₙ n =ᵐ[volume] coordinateGradient (f n) := by
    change Dₙ n =ᵐ[volume] (fun x => WithLp.toLp 2 (fun i : Fin 4 =>
      fderiv ℝ (f n) x (EuclideanSpace.basisFun (Fin 4) ℝ i)))
    simpa only [EuclideanSpace.basisFun_apply] using hD n
  have htrans : Continuous (fun w : Lp (MatrixFiber rank) 2 (volume : Measure Domain) =>
      translate w h) := by
    change Continuous (fun w : Lp (MatrixFiber rank) 2 (volume : Measure Domain) => DomAddAct.mk h +ᵥ w)
    exact (continuous_const (y := DomAddAct.mk h)).vadd continuous_id
  have hlim := ((htrans.tendsto q).comp hqlim).sub hqlim
  exact le_of_tendsto_of_tendsto hlim.norm (hDlim.norm.const_mul ‖h‖)
    (Eventually.of_forall (fun n =>
      smooth_norm_translate_sub_le (qₙ n) (Dₙ n) ((hf n).of_le (by simp)) (hq n) (hDc n) h))

/-- Quantitative uniform mollification error; the kernel radius times the
actual L2 weak gradient norm controls the L2 error. -/
theorem norm_average_sub_le (φ : ContDiffBump (0 : Domain))
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient univ q D) :
    ‖average φ q - q‖ ≤ φ.rOut * ‖D‖ := by
  have hconst : Integrable (fun y : Domain => φ.normed volume y • q) volume :=
    (φ.integrable_normed (μ := volume)).smul_const q
  have herror : average φ q - q =
      ∫ y, φ.normed volume y • (translate q (-y) - q) := by
    rw [LpMollification.average_eq_integral]
    calc
      _ = (∫ y, φ.normed volume y • translate q (-y)) -
          ∫ y, φ.normed volume y • q := by rw [φ.integral_normed_smul]
      _ = _ := by
        rw [← integral_sub (integrable_average φ q) hconst]
        congr 1
        funext y
        exact (smul_sub _ _ _).symm
  rw [herror]
  apply (norm_integral_le_integral_norm _).trans
  have hbd : ∀ y : Domain,
      ‖φ.normed volume y • (translate q (-y) - q)‖ ≤
        φ.normed volume y * (φ.rOut * ‖D‖) := by
    intro y
    by_cases hy : φ.normed volume y = 0
    · simp only [hy, zero_smul, norm_zero, zero_mul, le_refl]
    · have hyn : ‖y‖ ≤ φ.rOut := by
        have hmem : y ∈ Function.support (φ.normed volume) := hy
        rw [φ.support_normed_eq] at hmem
        exact (by simpa using hmem : ‖y‖ < φ.rOut).le
      rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
      exact (norm_translate_sub_le q D hweak (-y)).trans
        (by simpa only [norm_neg] using mul_le_mul_of_nonneg_right hyn (norm_nonneg D))
  calc
    _ ≤ ∫ y, φ.normed volume y * (φ.rOut * ‖D‖) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((φ.integrable_normed (μ := volume)).mul_const _)
      exact Eventually.of_forall hbd
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

end
end YangMillsUniqueness.Spatial.WeakTranslationEstimate
