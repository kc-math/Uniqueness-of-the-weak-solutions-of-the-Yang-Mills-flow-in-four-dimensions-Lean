import YangMillsUniqueness.Spatial.LpDilation
import YangMillsUniqueness.Spatial.SmoothWeakGradient

/-!
# Dilation of an actual distributional gradient

The weak identity is transported by an affine change of variables in its
compact smooth scalar tests. No extension of the weak derivative across
the boundary, or density of smooth fields, is assumed.
-/

namespace YangMillsUniqueness.Spatial.WeakGradientDilation

noncomputable section
open MeasureTheory Geometry Set ContinuousLinearMap
open WeakCoulombAlignment LpDilation
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

/-- The positive dilation is a genuine homeomorphism. -/
def dilationHomeomorph (c : Domain) {t : ℝ} (ht : 0 < t) : Domain ≃ₜ Domain where
  toFun := dilate c t
  invFun := dilate c t⁻¹
  left_inv := dilate_inv_dilate c ht
  right_inv := by
    intro x
    simpa only [inv_inv] using dilate_inv_dilate c (inv_pos.mpr ht) x
  continuous_toFun := continuous_dilate c t
  continuous_invFun := continuous_dilate c t⁻¹

theorem contDiff_dilate (c : Domain) (t : ℝ) : ContDiff ℝ ∞ (dilate c t) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul t)

theorem testDerivative_comp_dilate {φ : Domain → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (c : Domain) (t : ℝ) (x : Domain) (i : Fin 4) :
    testDerivative (φ ∘ dilate c t) x i = t * testDerivative φ (dilate c t x) i := by
  have hd : HasFDerivAt (dilate c t) (t • ContinuousLinearMap.id ℝ Domain) x := by
    convert (((hasFDerivAt_id x).sub_const c).const_smul t).const_add c using 1; rfl
  have hc := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x hd
  rw [testDerivative, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, testDerivative]

theorem integrable_comp_dilate {V : Type*} [NormedAddCommGroup V]
    (c : Domain) {t : ℝ} (ht : 0 < t) {f : Domain → V}
    (hf : Integrable f volume) : Integrable (f ∘ dilate c t) volume := by
  apply Integrable.comp_measurable _ (continuous_dilate c t).measurable
  rw [map_dilate c ht]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem integral_comp_dilate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Domain) {t : ℝ} (ht : 0 < t) (f : Domain → V) :
    (∫ x, f (dilate c t x)) = (t⁻¹ ^ 4) • ∫ x, f x := by
  change (∫ x, f ((dilationHomeomorph c ht).toMeasurableEquiv x)) = _
  rw [← integral_map_equiv (dilationHomeomorph c ht).toMeasurableEquiv f]
  change (∫ x, f x ∂Measure.map (dilate c t) volume) = _
  rw [map_dilate c ht, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

/-- The raw distributional identity under dilation on any domain. -/
theorem weakGradient_dilate_preimage {U : Set Domain}
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hweak : WeakGradient U q D) (c : Domain) {t : ℝ} (ht : 0 < t) :
    WeakGradient (dilate c t ⁻¹' U) (q ∘ dilate c t)
      (fun x => t • D (dilate c t x)) := by
  intro φ hφ hs hinside i
  let ψ : Domain → ℝ := φ ∘ dilate c t⁻¹
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_dilate c t⁻¹)
  have hsψ : HasCompactSupport ψ :=
    hs.comp_homeomorph (dilationHomeomorph c (inv_pos.mpr ht))
  have htψ : tsupport ψ ⊆ U := by
    have hsub : tsupport ψ ⊆ dilate c t⁻¹ ⁻¹' tsupport φ := by
      apply closure_minimal
      · intro x hx
        exact subset_tsupport φ hx
      · exact (isClosed_tsupport φ).preimage (continuous_dilate c t⁻¹)
    intro y hy
    have hm := hinside (hsub hy)
    change dilate c t (dilate c t⁻¹ y) ∈ U at hm
    have he : dilate c t (dilate c t⁻¹ y) = y := by
      simpa only [inv_inv] using dilate_inv_dilate c (inv_pos.mpr ht) y
    rwa [he] at hm
  obtain ⟨hFi, hGi, hFG⟩ := hweak ψ hψ hsψ htψ i
  let F : Domain → MatrixFiber rank := fun y => testDerivative ψ y i • q y
  let G : Domain → MatrixFiber rank := fun y => ψ y • D y i
  have hzF : ∀ y, y ∉ U → F y = 0 := by
    intro y hy
    have hn : y ∉ tsupport ψ := fun hm => hy (htψ hm)
    simp [F, testDerivative, fderiv_of_notMem_tsupport ℝ hn]
  have hzG : ∀ y, y ∉ U → G y = 0 := by
    intro y hy
    have hn : y ∉ tsupport ψ := fun hm => hy (htψ hm)
    simp [G, image_eq_zero_of_notMem_tsupport hn]
  have hFi' : Integrable F volume :=
    (show IntegrableOn F U volume from hFi).integrable_of_forall_notMem_eq_zero hzF
  have hGi' : Integrable G volume :=
    (show IntegrableOn G U volume from hGi).integrable_of_forall_notMem_eq_zero hzG
  have hFG' : (∫ y, F y) = -(∫ y, G y) := by
    change (∫ y in U, F y) = -(∫ y in U, G y) at hFG
    simpa only [setIntegral_eq_integral_of_forall_compl_eq_zero hzF,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzG] using hFG
  have hFpull : (fun x => testDerivative φ x i • q (dilate c t x)) =
      fun x => t • F (dilate c t x) := by
    funext x
    simp only [F, ψ, testDerivative_comp_dilate hφ,
      dilate_inv_dilate c ht, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ ht.ne', one_mul]
  have hGpull : (fun x => φ x • (t • D (dilate c t x)) i) =
      fun x => t • G (dilate c t x) := by
    funext x
    simp only [G, ψ, Function.comp_apply, dilate_inv_dilate c ht,
      PiLp.smul_apply]
    exact smul_comm _ _ _
  have hFpulli := (integrable_comp_dilate c ht hFi').fun_smul t
  have hGpulli := (integrable_comp_dilate c ht hGi').fun_smul t
  simp only [Function.comp_apply] at hFpulli hGpulli
  rw [← hFpull] at hFpulli
  rw [← hGpull] at hGpulli
  refine ⟨hFpulli.restrict, hGpulli.restrict, ?_⟩
  have hz₁ : ∀ x, x ∉ dilate c t ⁻¹' U → testDerivative φ x i • q (dilate c t x) = 0 := by
    intro x hx
    have hn : x ∉ tsupport φ := fun hm => hx (hinside hm)
    simp [testDerivative, fderiv_of_notMem_tsupport ℝ hn]
  have hz₂ : ∀ x, x ∉ dilate c t ⁻¹' U → φ x • (t • D (dilate c t x)) i = 0 := by
    intro x hx
    have hn : x ∉ tsupport φ := fun hm => hx (hinside hm)
    simp [image_eq_zero_of_notMem_tsupport hn]
  change (∫ x in dilate c t ⁻¹' U, testDerivative φ x i • q (dilate c t x)) =
    -(∫ x in dilate c t ⁻¹' U, φ x • (t • D (dilate c t x)) i)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz₂, hFpull, hGpull,
    integral_smul, integral_smul, integral_comp_dilate c ht,
    integral_comp_dilate c ht, hFG', smul_neg, smul_neg]

theorem preimage_ball_dilate (c : Domain) (R : ℝ) {t : ℝ} (ht : 0 < t) :
    dilate c t ⁻¹' Metric.ball c R = Metric.ball c (R / t) := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, dilate,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  rw [lt_div_iff₀ ht, mul_comm]

/-- Dilating inward exposes a larger open ball on which the actual weak
derivative is the correspondingly scaled pullback. -/
theorem weakGradient_dilate {c : Domain} {R t : ℝ} (ht : 0 < t)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hweak : WeakGradient (Metric.ball c R) q D) :
    WeakGradient (Metric.ball c (R / t)) (q ∘ dilate c t)
      (fun x => t • D (dilate c t x)) := by
  simpa only [preimage_ball_dilate c R ht] using weakGradient_dilate_preimage hweak c ht

/-- The genuine global L2 pullback classes satisfy the same local weak
identity; no global weak derivative of the original field is required. -/
theorem weakGradient_dilateLp {c : Domain} {R t : ℝ} (ht : 0 < t)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient (Metric.ball c R) q D) :
    WeakGradient (Metric.ball c (R / t)) (dilateLp c t ht q)
      (t • dilateLp c t ht D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) := by
  apply SmoothWeakGradient.weakGradient_congr (weakGradient_dilate ht hweak)
  · exact ae_restrict_of_ae (dilateLp_ae c t ht q).symm
  · apply ae_restrict_of_ae
    filter_upwards [dilateLp_ae c t ht D, Lp.coeFn_smul t (dilateLp c t ht D)]
      with x hx hs
    rw [hs]
    change t • D (dilate c t x) = t • dilateLp c t ht D x
    rw [hx]
    rfl

end
end YangMillsUniqueness.Spatial.WeakGradientDilation
