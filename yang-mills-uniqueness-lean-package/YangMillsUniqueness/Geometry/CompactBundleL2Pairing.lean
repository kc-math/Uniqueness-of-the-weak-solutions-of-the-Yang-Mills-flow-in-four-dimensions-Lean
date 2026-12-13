import YangMillsUniqueness.Geometry.CompactBundleL2Space
import YangMillsUniqueness.Geometry.CompactIntrinsicEnergy

/-!
# The intrinsic L2 pairing of actual global bundle one-forms

The pairing uses the actual tangent orthonormal frame, bundle metric,
and Riemannian volume. Its integrability and uniform norm comparisons
follow from the constructed compact chart cover. Orthogonal frame
changes are geometric hypotheses; no analytic comparison is supplied.
-/

namespace YangMillsUniqueness.Geometry.CompactBundleL2Pairing
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
abbrev Space : Type _ := CompactBundleL2Space.Space (rank := rank) (E := E)
local instance : Nonempty (Index (rank := rank) (E := E)) := by
  obtain ⟨i,_⟩ := CompactBundleCover.covers (rank := rank) (E := E)
    (Classical.choice (inferInstance : Nonempty M))
  exact ⟨i⟩

def density (z w : Space (rank := rank) (E := E)) (x : M) : ℝ :=
  ∑ a : Fin 4, CompactReferenceMetric.form (rank := rank) x
    (CompactBundleL2Space.representative (rank := rank) (E := E) z x (orthonormalFrame x a))
    (CompactBundleL2Space.representative (rank := rank) (E := E) w x (orthonormalFrame x a))

def pairing (z w : Space (rank := rank) (E := E)) : ℝ :=
  ∫ x, density z w x ∂RiemannianVolume.volume

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem density_self_nonneg (z : Space (rank := rank) (E := E)) (x : M) :
    0 ≤ density z z x :=
  CompactReferenceMetric.oneDensity_nonneg _ _

omit [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
private theorem ae_of_patches {P : M → Prop}
    (hP : ∀ i : Index (rank := rank) (E := E),
      ∀ᵐ x ∂RiemannianVolume.volume.restrict (CompactBundleCover.patches i).region, P x) :
    ∀ᵐ x ∂RiemannianVolume.volume, P x := by
  have h (i : Index (rank := rank) (E := E)) :
      ∀ᵐ x ∂RiemannianVolume.volume, x ∈ (CompactBundleCover.patches i).region → P x :=
    (ae_restrict_iff' (CompactBundleCover.patches i).region_open.measurableSet).mp (hP i)
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨i,hi⟩ := CompactBundleCover.covers (rank := rank) (E := E) x
  exact hx i hi

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem representative_add (z w : Space (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume,
      CompactBundleL2Space.representative (rank := rank) (E := E) (z+w) x =
        CompactBundleL2Space.representative (rank := rank) (E := E) z x +
        CompactBundleL2Space.representative (rank := rank) (E := E) w x := by
  apply ae_of_patches (rank := rank) (E := E)
  intro i
  apply (RiemannianPatchAE.ae_iff (CompactBundleCover.patches i)).mpr
  have hc : ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U,
      CompactBundleL2Space.localValue (rank := rank) (E := E) i (z+w) y =
        CompactBundleL2Space.localValue (rank := rank) (E := E) i z y +
        CompactBundleL2Space.localValue (rank := rank) (E := E) i w y := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [CompactBundleL2Space.representative_coefficients (rank := rank) (E := E) (z+w) i,
    CompactBundleL2Space.representative_coefficients (rank := rank) (E := E) z i,
    CompactBundleL2Space.representative_coefficients (rank := rank) (E := E) w i,
    hc,ae_restrict_mem (CompactBundleCover.patches i).open_patch.measurableSet] with y hzw hz hw hc hy
  apply BundleOverlapCoefficients.coefficients_injective (CompactBundleCover.frames i)
    (CompactBundleCover.centers i)
    (CompactBundleL2Space.representative (rank := rank) (E := E) (z+w))
    (fun x => CompactBundleL2Space.representative (rank := rank) (E := E) z x +
      CompactBundleL2Space.representative (rank := rank) (E := E) w x)
    ((CompactBundleCover.patches i).patch_target hy)
    (CompactBundleCover.frame_domain i hy)
  intro j
  rw [hzw j]
  have hlin : BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i)
      (CompactBundleCover.centers i) (fun x =>
        CompactBundleL2Space.representative (rank := rank) (E := E) z x +
        CompactBundleL2Space.representative (rank := rank) (E := E) w x) y j =
    BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i)
      (CompactBundleCover.centers i) (CompactBundleL2Space.representative (rank := rank) (E := E) z) y j +
    BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i)
      (CompactBundleCover.centers i) (CompactBundleL2Space.representative (rank := rank) (E := E) w) y j := by
    simp only [BundleOneFormCoordinates.coefficients,add_apply,map_add]
  rw [hlin,hz j,hw j]
  exact congrArg (fun A => A j) hc

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem representative_smul (c : ℝ) (z : Space (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume,
      CompactBundleL2Space.representative (rank := rank) (E := E) (c • z) x =
        c • CompactBundleL2Space.representative (rank := rank) (E := E) z x := by
  apply ae_of_patches (rank := rank) (E := E)
  intro i
  apply (RiemannianPatchAE.ae_iff (CompactBundleCover.patches i)).mpr
  have hc : ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U,
      CompactBundleL2Space.localValue (rank := rank) (E := E) i (c • z) y =
        c • CompactBundleL2Space.localValue (rank := rank) (E := E) i z y := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [CompactBundleL2Space.representative_coefficients (rank := rank) (E := E) (c • z) i,
    CompactBundleL2Space.representative_coefficients (rank := rank) (E := E) z i,
    hc,ae_restrict_mem (CompactBundleCover.patches i).open_patch.measurableSet] with y hcz hz hc hy
  apply BundleOverlapCoefficients.coefficients_injective (CompactBundleCover.frames i)
    (CompactBundleCover.centers i)
    (CompactBundleL2Space.representative (rank := rank) (E := E) (c • z))
    (fun x => c • CompactBundleL2Space.representative (rank := rank) (E := E) z x)
    ((CompactBundleCover.patches i).patch_target hy)
    (CompactBundleCover.frame_domain i hy)
  intro j
  rw [hcz j]
  have hlin : BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i)
      (CompactBundleCover.centers i) (fun x =>
        c • CompactBundleL2Space.representative (rank := rank) (E := E) z x) y j =
    c • BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i)
      (CompactBundleCover.centers i) (CompactBundleL2Space.representative (rank := rank) (E := E) z) y j := by
    simp only [BundleOneFormCoordinates.coefficients,smul_apply,map_smul]
  rw [hlin,hz j]
  exact congrArg (fun A => A j) hc

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

variable (horth : CompactReferenceMetric.OrthogonalChanges (rank := rank) (E := E))

include horth in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem local_self_density (i : Index (rank := rank) (E := E))
    (z : Space (rank := rank) (E := E)) {y : Domain} (hy : y ∈ (CompactBundleCover.patches i).U) :
    CompactReferenceMetric.oneDensity (rank := rank)
      (BundleAtlasL2Gluing.localSection CompactBundleCover.centers CompactBundleCover.patches
        CompactBundleCover.frames z i) ((chartAt Domain (CompactBundleCover.centers i)).symm y) =
      ManifoldIntrinsicEnergy.oneNormSq (CompactBundleCover.centers i) y
        (CompactBundleL2Space.localValue (rank := rank) (E := E) i z y) := by
  let s := CompactBundleCover.patches i
  let p := CompactBundleCover.centers i
  have hx := CompactBundleCover.frame_domain i hy
  simp only [CompactReferenceMetric.oneDensity,CompactReferenceMetric.form_in_frame horth i hx,
    real_inner_self_eq_norm_sq]
  rw [ManifoldIntrinsicEnergy.one_intrinsic p (s.patch_target hy) (orthonormalFrame _)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [BundleAtlasL2Gluing.localSection,BundleOneFormCoordinates.lift,ContinuousLinearMap.comp_apply]
  rw [(CompactBundleCover.frames i).continuousLinearMapAt_symmL hx,
    (chartAt Domain (CompactBundleCover.centers i)).right_inv (s.patch_target hy)]
  rfl

include horth in
omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem local_self_realization (z : Space (rank := rank) (E := E)) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U,
      density z z ((chartAt Domain (CompactBundleCover.centers i)).symm y) =
        ManifoldIntrinsicEnergy.oneNormSq (CompactBundleCover.centers i) y
          (CompactBundleL2Space.localValue (rank := rank) (E := E) i z y) := by
  have ha := BundleAtlasL2Gluing.glued_ae (CompactBundleCover.centers (rank := rank) (E := E))
    CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.frame_domain CompactBundleCover.covers z i
  filter_upwards [(RiemannianPatchAE.ae_iff (CompactBundleCover.patches i)).mp ha,
    ae_restrict_mem (CompactBundleCover.patches i).open_patch.measurableSet] with y ha hy
  change CompactBundleL2Space.representative (rank := rank) (E := E) z _ = _ at ha
  change CompactReferenceMetric.oneDensity (rank := rank)
    (CompactBundleL2Space.representative (rank := rank) (E := E) z) _ = _
  rw [CompactReferenceMetric.oneDensity_congr ha,local_self_density horth i z hy]

include horth in
theorem patch_self_integral (z : Space (rank := rank) (E := E)) (i : Index (rank := rank) (E := E)) :
    IntegrableOn (density z z) (CompactBundleCover.patches i).region RiemannianVolume.volume ∧
      (∫ x in (CompactBundleCover.patches i).region, density z z x ∂RiemannianVolume.volume) =
        (CompactBundleCover.patches i).oneEnergy (CompactBundleL2Space.localValue (rank := rank) (E := E) i z) := by
  let s := CompactBundleCover.patches i
  let A := CompactBundleL2Space.localValue (rank := rank) (E := E) i z
  have hA := IntrinsicCoefficientIntegral.one s A
  have h := RiemannianPatchIntegral.realization s (density z z)
    (fun y => ManifoldIntrinsicEnergy.oneNormSq (CompactBundleCover.centers i) y (A y)) hA
    (local_self_realization horth z i)
  exact ⟨h.1,h.2.trans (s.oneEnergy_eq_volume A).symm⟩

include horth in
theorem self_integrable (z : Space (rank := rank) (E := E)) :
    Integrable (density z z) RiemannianVolume.volume :=
  FiniteCoverIntegral.integrable RiemannianVolume.volume
    (fun i : Index (rank := rank) (E := E) => (CompactBundleCover.patches i).region)
    CompactBundleCover.covers (density z z) (fun i => (patch_self_integral horth z i).1)

include horth in
theorem cover_bounds (z : Space (rank := rank) (E := E)) :
    pairing z z ≤ ∑ i : Index (rank := rank) (E := E),
      (CompactBundleCover.patches i).oneEnergy (CompactBundleL2Space.localValue (rank := rank) (E := E) i z) ∧
    (∑ i : Index (rank := rank) (E := E),
      (CompactBundleCover.patches i).oneEnergy (CompactBundleL2Space.localValue (rank := rank) (E := E) i z)) ≤
        (Fintype.card (Index (rank := rank) (E := E)) : ℝ) * pairing z z := by
  have hb := FiniteCoverIntegral.bounds RiemannianVolume.volume
    (fun i : Index (rank := rank) (E := E) => (CompactBundleCover.patches i).region)
    (fun i => (CompactBundleCover.patches i).region_open.measurableSet) CompactBundleCover.covers
    (density z z) (fun i => (patch_self_integral horth z i).1) (density_self_nonneg z)
  have he : (∑ i : Index (rank := rank) (E := E),
      ∫ x in (CompactBundleCover.patches i).region, density z z x ∂RiemannianVolume.volume) =
      ∑ i : Index (rank := rank) (E := E),
        (CompactBundleCover.patches i).oneEnergy (CompactBundleL2Space.localValue (rank := rank) (E := E) i z) :=
    Finset.sum_congr rfl (fun i _ => (patch_self_integral horth z i).2)
  rwa [he] at hb

include horth in
theorem exists_uniform_bounds : ∃ l U : ℝ, 0 < l ∧ 0 < U ∧
    ∀ z : Space (rank := rank) (E := E),
      l * ‖z‖ ^ 2 ≤ pairing z z ∧ pairing z z ≤ U * ‖z‖ ^ 2 := by
  classical
  let lo := fun i : Index (rank := rank) (E := E) =>
    (CompactBundleCover.patches i).densityLower / (CompactBundleCover.patches i).traceBound
  let up := fun i : Index (rank := rank) (E := E) =>
    (CompactBundleCover.patches i).densityUpper * (CompactBundleCover.patches i).inverseTraceBound
  obtain ⟨imin,_,hmin⟩ := Finset.univ.exists_min_image lo Finset.univ_nonempty
  obtain ⟨imax,_,hmax⟩ := Finset.univ.exists_max_image up Finset.univ_nonempty
  have hl : 0 < lo imin := div_pos (CompactBundleCover.patches imin).densityLower_pos
    (CompactBundleCover.patches imin).traceBound_pos
  have hu : 0 < up imax := mul_pos (CompactBundleCover.patches imax).densityUpper_pos
    (CompactBundleCover.patches imax).inverseTraceBound_pos
  have hb (z : Space (rank := rank) (E := E)) :
      lo imin * ‖z‖ ^ 2 ≤ (∑ i : Index (rank := rank) (E := E),
        (CompactBundleCover.patches i).oneEnergy (CompactBundleL2Space.localValue (rank := rank) (E := E) i z)) ∧
      (∑ i : Index (rank := rank) (E := E),
        (CompactBundleCover.patches i).oneEnergy (CompactBundleL2Space.localValue (rank := rank) (E := E) i z)) ≤
          up imax * ‖z‖ ^ 2 := by
    rw [BundleAtlasL2Space.norm_sq (CompactBundleCover.centers (rank := rank) (E := E))
      CompactBundleCover.patches CompactBundleCover.frames z]
    constructor
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ i)) (sq_nonneg _)).trans
          ((CompactBundleCover.patches i).one_integrable_and_bounds
            (CompactBundleL2Space.localValue (rank := rank) (E := E) i z)).2.1
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        ((CompactBundleCover.patches i).one_integrable_and_bounds
          (CompactBundleL2Space.localValue (rank := rank) (E := E) i z)).2.2.trans
            (mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ i)) (sq_nonneg _))
  have hN : 0 < (Fintype.card (Index (rank := rank) (E := E)) : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨lo imin / Fintype.card (Index (rank := rank) (E := E)),up imax,div_pos hl hN,hu,fun z => ?_⟩
  have hc := cover_bounds horth z
  constructor
  · have hlow : lo imin * ‖z‖ ^ 2 ≤ pairing z z * (Fintype.card (Index (rank := rank) (E := E)) : ℝ) :=
      ((hb z).1.trans hc.2).trans_eq (mul_comm _ _)
    have hd := (div_le_iff₀ hN).mpr hlow
    simpa only [div_mul_eq_mul_div] using hd
  · exact hc.1.trans (hb z).2

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem density_symm (z w : Space (rank := rank) (E := E)) (x : M) :
    density z w x = density w z x := by
  apply Finset.sum_congr rfl
  intro a _
  exact BundleFrameMetric.symm _ _ x _ _

theorem density_add_left (z w v : Space (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume, density (z+w) v x = density z v x+density w v x := by
  filter_upwards [representative_add z w] with x hx
  simp only [density,hx,add_apply,map_add,Finset.sum_add_distrib]

theorem density_smul_left (c : ℝ) (z w : Space (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume, density (c • z) w x = c * density z w x := by
  filter_upwards [representative_smul c z] with x hx
  simp only [density,hx,smul_apply,map_smul,smul_eq_mul,Finset.mul_sum]

theorem density_polarization (z w : Space (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume,
      density z w x = ((density (z+w) (z+w) x-density z z x)-density w w x)/2 := by
  filter_upwards [density_add_left z w (z+w),density_add_left z w z,density_add_left z w w]
    with x h hzz hww
  have hz : density z (z+w) x=density z z x+density z w x := by
    rw [density_symm z (z+w),hzz,density_symm w z]
  have hw : density w (z+w) x=density z w x+density w w x := by
    rw [density_symm w (z+w),hww]
  rw [h,hz,hw]
  ring

include horth in
theorem integrable (z w : Space (rank := rank) (E := E)) :
    Integrable (density z w) RiemannianVolume.volume :=
  ((((self_integrable horth (z+w)).sub (self_integrable horth z)).sub
    (self_integrable horth w)).div_const 2).congr
      (Filter.Eventually.mono (density_polarization z w) fun _ hx => hx.symm)

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem pairing_symm (z w : Space (rank := rank) (E := E)) : pairing z w = pairing w z :=
  integral_congr_ae (Filter.Eventually.of_forall (density_symm z w))

include horth in
theorem pairing_add_left (z w v : Space (rank := rank) (E := E)) :
    pairing (z+w) v = pairing z v+pairing w v := by
  rw [pairing,integral_congr_ae (density_add_left z w v),integral_add (integrable horth z v)
    (integrable horth w v)]
  rfl

theorem pairing_smul_left (c : ℝ) (z w : Space (rank := rank) (E := E)) :
    pairing (c • z) w = c * pairing z w := by
  rw [pairing,integral_congr_ae (density_smul_left c z w),integral_const_mul]
  rfl

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem pairing_self_nonneg (z : Space (rank := rank) (E := E)) : 0 ≤ pairing z z :=
  integral_nonneg (density_self_nonneg z)

include horth in
theorem pairing_definite (z : Space (rank := rank) (E := E)) (hz : pairing z z=0) : z=0 := by
  obtain ⟨l,U,hl,_,hb⟩ := exists_uniform_bounds horth
  have h := (hb z).1
  rw [hz] at h
  have hn : ‖z‖ ^ 2=0 := le_antisymm ((mul_le_mul_iff_right₀ hl).mp (by simpa only [mul_zero] using h)) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

@[implicit_reducible] def core : InnerProductSpace.Core ℝ (Space (rank := rank) (E := E)) where
  inner := pairing
  conj_inner_symm z w := by simpa only [conj_trivial] using pairing_symm w z
  re_inner_nonneg z := pairing_self_nonneg z
  add_left z w v := pairing_add_left horth z w v
  smul_left z w c := by simpa only [conj_trivial] using pairing_smul_left c z w
  definite z hz := pairing_definite horth z hz

theorem core_inner (z w : Space (rank := rank) (E := E)) : (core horth).inner z w=pairing z w := rfl

end
end YangMillsUniqueness.Geometry.CompactBundleL2Pairing
