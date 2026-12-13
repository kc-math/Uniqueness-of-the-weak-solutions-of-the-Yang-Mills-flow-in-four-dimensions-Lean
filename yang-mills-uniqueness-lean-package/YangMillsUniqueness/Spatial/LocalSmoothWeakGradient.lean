import YangMillsUniqueness.Spatial.SmoothWeakGradient

/-!
# Local C1 fields have their actual weak spatial derivatives

Only C1 regularity on the open test domain is needed. A compact test
times the field is globally C1 because it vanishes near every point
outside the test support. Its actual integral derivative is zero.
There is no extension assumption on the original field.
-/

namespace YangMillsUniqueness.Spatial.LocalSmoothWeakGradient
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment BallPoincare
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

private theorem eventually_smul_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Domain → ℝ} (f : Domain → V) {x : Domain} (hx : x ∉ tsupport a) :
    (fun y => a y • f y) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_tsupport a |>.isOpen_compl.mem_nhds hx] with y hy
  rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

theorem continuous_smul_on_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set Domain} (hU : IsOpen U) {a : Domain → ℝ} {f : Domain → V}
    (ha : Continuous a) (hf : ContinuousOn f U) (hs : tsupport a ⊆ U) :
    Continuous (fun x => a x • f x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact ha.continuousAt.smul (hf.continuousAt (hU.mem_nhds hx))
  · exact continuousAt_const.congr_of_eventuallyEq
      (eventually_smul_zero f (fun h => hx (hs h)))

theorem contDiff_smul_on_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set Domain} (hU : IsOpen U) {a : Domain → ℝ} {f : Domain → V}
    (ha : ContDiff ℝ 1 a) (hf : ContDiffOn ℝ 1 f U) (hs : tsupport a ⊆ U) :
    ContDiff ℝ 1 (fun x => a x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact ha.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_smul_zero f (fun h => hx (hs h)))

/-- The compact test product supplies the entire integration-by-parts
argument for a locally C1 field, including integrability. -/
theorem weakGradient_coordinateGradient_on {rank : ℕ} {U : Set Domain}
    (hU : IsOpen U) {f : Domain → MatrixFiber rank} (hf : ContDiffOn ℝ 1 f U) :
    WeakGradient U f (coordinateGradient f) := by
  intro φ hφ hs hu i
  let v : Domain := EuclideanSpace.single i 1
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hDφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsDφ : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
    apply closure_minimal
    · intro x hx
      by_contra hn
      have hz := fderiv_of_notMem_tsupport ℝ hn
      exact hx (by simp only [hz, zero_apply])
    · exact isClosed_tsupport φ
  have hDf : ContinuousOn (fun x => fderiv ℝ f x v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hi1 : Integrable (fun x => fderiv ℝ φ x v • f x) volume :=
    (continuous_smul_on_support hU hDφ hf.continuousOn (hsDφ.trans hu)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v).smul_right
  have hi2 : Integrable (fun x => φ x • fderiv ℝ f x v) volume :=
    (continuous_smul_on_support hU hφ.continuous hDf hu).integrable_of_hasCompactSupport hs.smul_right
  let F : Domain → MatrixFiber rank := fun x => φ x • f x
  have hF : ContDiff ℝ 1 F := contDiff_smul_on_support hU hφ1 hf hu
  have hsF : HasCompactSupport F := hs.smul_right
  have hiF : Integrable F volume := hF.continuous.integrable_of_hasCompactSupport hsF
  have hiDF : Integrable (fun x => fderiv ℝ F x v) volume :=
    ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hsF.fderiv_apply ℝ v)
  have hzero : (∫ x, fderiv ℝ F x v) = 0 := by
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (f := fun _ : Domain => (1 : ℝ)) (g := F) (v := v)
      (by simp) (by simpa only [one_smul] using hiDF)
      (by simpa only [one_smul] using hiF)
      (fun _ _ => differentiableAt_const (1 : ℝ))
      (fun x _ => hF.differentiable (by simp) x)
    simpa using h
  have he (x : Domain) : fderiv ℝ F x v = fderiv ℝ φ x v • f x + φ x • fderiv ℝ f x v := by
    by_cases hx : x ∈ U
    · have hh := fderiv_fun_smul (hφ1.differentiable (by simp) x)
        ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      change fderiv ℝ F x = _ at hh
      rw [hh, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      exact add_comm _ _
    · have hn : x ∉ tsupport φ := fun hm => hx (hu hm)
      have hDF : fderiv ℝ F x = 0 :=
        (hasFDerivAt_const (0 : MatrixFiber rank) x).congr_of_eventuallyEq
          (eventually_smul_zero f hn) |>.fderiv
      simp only [hDF, zero_apply, fderiv_of_notMem_tsupport ℝ hn,
        image_eq_zero_of_notMem_tsupport hn, zero_smul, add_zero]
  have heq : (∫ x, fderiv ℝ φ x v • f x) = -(∫ x, φ x • fderiv ℝ f x v) := by
    rw [show (fun x => fderiv ℝ F x v) =
      (fun x => fderiv ℝ φ x v • f x + φ x • fderiv ℝ f x v) from funext he,
      integral_add hi1 hi2] at hzero
    exact eq_neg_iff_add_eq_zero.mpr hzero
  have hz1 : ∀ x, x ∉ U → fderiv ℝ φ x v • f x = 0 := by
    intro x hx
    simp only [fderiv_of_notMem_tsupport ℝ (fun h => hx (hu h)),
      zero_apply, zero_smul]
  have hz2 : ∀ x, x ∉ U → φ x • fderiv ℝ f x v = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hu h)), zero_smul]
  refine ⟨hi1.restrict, ?_, ?_⟩
  · simpa only [SmoothWeakGradient.coordinateGradient_apply, v, domainMeasure] using hi2.restrict (s := U)
  · change (∫ x in U, fderiv ℝ φ x v • f x) = -(∫ x in U, φ x • coordinateGradient f x i)
    simp only [SmoothWeakGradient.coordinateGradient_apply]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
    exact heq

end
end YangMillsUniqueness.Spatial.LocalSmoothWeakGradient
