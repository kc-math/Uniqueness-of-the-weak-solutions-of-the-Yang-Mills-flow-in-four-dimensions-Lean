import YangMillsUniqueness.Spatial.ScalarLaplacianProduct
import YangMillsUniqueness.Spatial.KelvinInversionGradient
import YangMillsUniqueness.Spatial.KelvinInversionMeasure
import YangMillsUniqueness.Spatial.KelvinBallExtension
import YangMillsUniqueness.Spatial.ScalarNeumannGluing
import YangMillsUniqueness.Geometry.CoordinateCurvature
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Actual L3 bounds for the glued Kelvin Laplacian source

The cutoff derivative constants are constructed from its actual smooth
compact support. The literal inversion formula controls the exterior
Laplacian by the same interior value, gradient and Laplacian. Annular
change of variables gives a bound independent of the input function.
No zero-normal or weak boundary regularity premise is needed for this
source estimate; the weak gluing identity is a separate theorem.
-/

namespace YangMillsUniqueness.Spatial.KelvinBallSourceEstimate
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution KelvinBallExtension
open KelvinInversionCalculus
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem cutoff_hasCompactSupport : HasCompactSupport cutoff :=
  outerCutoff.hasCompactSupport.mul_right

private theorem first_bound_exists : ∃ A : ℝ, ∀ x : Domain, ‖fderiv ℝ cutoff x‖ ≤ A :=
  (cutoff_hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (cutoff_contDiff.continuous_fderiv (by simp))

private theorem laplacian_bound_exists : ∃ B : ℝ, ∀ x : Domain, ‖laplacian cutoff x‖ ≤ B :=
  (compact_laplacian cutoff_hasCompactSupport).exists_bound_of_continuous
    (smooth_laplacian cutoff_contDiff).continuous

def firstBound : ℝ := max 1 (Classical.choose first_bound_exists)
def laplacianBound : ℝ := max 1 (Classical.choose laplacian_bound_exists)
def coefficient : ℝ := 9+8*firstBound+laplacianBound
def constant : ℝ := 1+256*coefficient

theorem firstBound_pos : 0 < firstBound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem laplacianBound_pos : 0 < laplacianBound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem coefficient_pos : 0 < coefficient := by unfold coefficient; linarith [firstBound_pos,laplacianBound_pos]
theorem constant_pos : 0 < constant := by unfold constant; linarith [coefficient_pos]

theorem norm_cutoff_first_le (x : Domain) : ‖fderiv ℝ cutoff x‖ ≤ firstBound :=
  (Classical.choose_spec first_bound_exists x).trans (le_max_right _ _)
theorem norm_cutoff_laplacian_le (x : Domain) : ‖laplacian cutoff x‖ ≤ laplacianBound :=
  (Classical.choose_spec laplacian_bound_exists x).trans (le_max_right _ _)
theorem norm_cutoff_le_one (x : Domain) : ‖cutoff x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (cutoff_nonneg x)]
  exact cutoff_le_one x

theorem norm_exterior_laplacian_le {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : Domain} (hx : x ∈ KelvinInversionMeasure.outerAnnulus) :
    ‖laplacian (exterior u) x‖ ≤ ‖laplacian u (inversion x)‖+
      (8+8*firstBound)*‖fderiv ℝ u (inversion x)‖+laplacianBound*‖u (inversion x)‖ := by
  change (1 : ℝ) < ‖x‖ ∧ ‖x‖ < 2 at hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith [hx.1])
  have hv : ContDiffAt ℝ (2 : ℕ∞) (u ∘ inversion) x :=
    (hu.contDiffAt.comp x (contDiffAt_inversion hx0)).of_le (by exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))
  have hp := ScalarLaplacianProduct.norm_laplacian_mul_le
    (cutoff_contDiff.contDiffAt.of_le (by exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)) : ContDiffAt ℝ (2 : ℕ∞) cutoff x) hv
  change ‖laplacian (exterior u) x‖ ≤
    ‖cutoff x‖*‖laplacian (u ∘ inversion) x‖+
      8*‖fderiv ℝ cutoff x‖*‖fderiv ℝ (u ∘ inversion) x‖+‖laplacian cutoff x‖*‖u (inversion x)‖ at hp
  apply hp.trans
  calc
    _ ≤ 1*(‖laplacian u (inversion x)‖+8*‖fderiv ℝ u (inversion x)‖)+
        8*firstBound*‖fderiv ℝ u (inversion x)‖+laplacianBound*‖u (inversion x)‖ := by
      gcongr
      · exact norm_cutoff_le_one x
      · exact KelvinInversionGradient.norm_laplacian_comp_le_outer hu hx.1.le hx.2.le
      · exact mul_nonneg (by norm_num) firstBound_pos.le
      · exact norm_cutoff_first_le x
      · exact KelvinInversionGradient.norm_fderiv_comp_le_outer hx.1.le (hu.differentiable (by simp) _)
      · exact norm_cutoff_laplacian_le x
    _ = _ := by ring

theorem norm_exterior_laplacian_le_coefficient {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : Domain} (hx : x ∈ KelvinInversionMeasure.outerAnnulus) :
    ‖laplacian (exterior u) x‖ ≤ coefficient*
      (‖laplacian u (inversion x)‖+‖fderiv ℝ u (inversion x)‖+‖u (inversion x)‖) := by
  apply (norm_exterior_laplacian_le hu hx).trans
  have h1 : 1 ≤ coefficient := by unfold coefficient; linarith [firstBound_pos,laplacianBound_pos]
  have h2 : 8+8*firstBound ≤ coefficient := by unfold coefficient; linarith [laplacianBound_pos]
  have h3 : laplacianBound ≤ coefficient := by unfold coefficient; linarith [firstBound_pos]
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (laplacian u (inversion x))),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg (fderiv ℝ u (inversion x))),
    mul_le_mul_of_nonneg_right h3 (norm_nonneg (u (inversion x)))]

theorem exterior_laplacian_zero_outer (u : Domain → ℝ) {x : Domain} (hx : 2 < ‖x‖) :
    laplacian (exterior u) x = 0 := by
  have he : exterior u =ᶠ[𝓝 x] (0 : Domain → ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact exterior_zero_outer u hy.le
  have hd (i : Fin 4) : derivative (exterior u) i =ᶠ[𝓝 x] (0 : Domain → ℝ) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    change derivative (exterior u) i y = 0
    rw [derivative,testDerivative,hy]
    simp only [fderiv_zero,Pi.zero_apply,zero_apply]
  unfold laplacian
  apply Finset.sum_eq_zero
  intro i _
  rw [derivative,testDerivative,(hd i).fderiv_eq]
  simp only [fderiv_zero,Pi.zero_apply,zero_apply]

theorem continuous_memLp_ball {V : Type*} [NormedAddCommGroup V] {q : Domain → V}
    (hq : Continuous q) : MemLp q 3 (domainMeasure (ball (0 : Domain) 1)) :=
  (CoordinateCurvature.memLp_restrict_compact q hq (closedBall (0 : Domain) 1) (isCompact_closedBall _ _) 3).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

def profile (u : Domain → ℝ) (x : Domain) : ℝ :=
  ‖laplacian u x‖+‖fderiv ℝ u x‖+‖u x‖

def source (u : Domain → ℝ) : Domain → ℝ := ScalarNeumannGluing.gluedSource 1 u (exterior u)

def majorant (u : Domain → ℝ) (x : Domain) : ℝ :=
  (ball (0 : Domain) 1).indicator (fun y => ‖laplacian u y‖) x+
    coefficient*KelvinInversionMeasure.outerAnnulus.indicator (fun y => profile u (inversion y)) x

theorem profile_nonneg (u : Domain → ℝ) (x : Domain) : 0 ≤ profile u x := by
  unfold profile
  positivity

theorem profile_memLp {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    MemLp (profile u) 3 (domainMeasure (ball (0 : Domain) 1)) :=
  ((continuous_memLp_ball (smooth_laplacian hu).continuous).norm.add
    (continuous_memLp_ball (hu.continuous_fderiv (by simp))).norm).add
      (continuous_memLp_ball hu.continuous).norm

theorem majorant_memLp {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    MemLp (majorant u) 3 (volume : Measure Domain) := by
  have hi : MemLp ((ball (0 : Domain) 1).indicator (fun y => ‖laplacian u y‖)) 3 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
      (continuous_memLp_ball (smooth_laplacian hu).continuous).norm
  have ho : MemLp (fun y => profile u (inversion y)) 3
      (volume.restrict KelvinInversionMeasure.outerAnnulus) := by
    rw [inversion_eq]
    exact KelvinInversionMeasure.memLp_comp_of_ball (profile_memLp hu)
  have hz := (memLp_indicator_iff_restrict KelvinInversionMeasure.measurableSet_outerAnnulus.nullMeasurableSet).mpr ho
  exact hi.add (hz.const_mul coefficient)

theorem source_aestronglyMeasurable {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    AEStronglyMeasurable (source u) (volume : Measure Domain) :=
  (Measurable.piecewise measurableSet_ball (smooth_laplacian hu).continuous.measurable
    (smooth_laplacian (exterior_contDiff hu)).continuous.measurable).aestronglyMeasurable

theorem source_le_majorant {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∀ᵐ x ∂(volume : Measure Domain), ‖source u x‖ ≤ majorant u x := by
  have h1 : ∀ᵐ x ∂(volume : Measure Domain), ‖x‖ ≠ 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0 : Domain) 1)] with x hx
    change x ∉ sphere (0 : Domain) 1 at hx
    simpa only [mem_sphere,dist_zero_right] using hx
  have h2 : ∀ᵐ x ∂(volume : Measure Domain), ‖x‖ ≠ 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0 : Domain) 2)] with x hx
    change x ∉ sphere (0 : Domain) 2 at hx
    simpa only [mem_sphere,dist_zero_right] using hx
  filter_upwards [h1,h2] with x hx1 hx2
  by_cases hi : x ∈ ball (0 : Domain) 1
  · have ho : x ∉ KelvinInversionMeasure.outerAnnulus := by
      intro hx
      change (1 : ℝ) < ‖x‖ ∧ ‖x‖ < 2 at hx
      have h := mem_ball.mp hi
      rw [dist_zero_right] at h
      linarith [hx.1]
    simp only [source,ScalarNeumannGluing.gluedSource,piecewise_eq_of_mem _ _ _ hi,
      majorant,indicator_of_mem hi,indicator_of_notMem ho,mul_zero,add_zero]
    exact le_rfl
  · have hn : 1 < ‖x‖ := lt_of_le_of_ne (le_of_not_gt (fun h => hi (by simpa only [mem_ball,dist_zero_right] using h))) hx1.symm
    by_cases hlt : ‖x‖ < 2
    · have ho : x ∈ KelvinInversionMeasure.outerAnnulus := ⟨hn,hlt⟩
      simp only [source,ScalarNeumannGluing.gluedSource,piecewise_eq_of_notMem _ _ _ hi,
        majorant,indicator_of_notMem hi,indicator_of_mem ho,zero_add]
      exact norm_exterior_laplacian_le_coefficient hu ho
    · have hgt : 2 < ‖x‖ := lt_of_le_of_ne (le_of_not_gt hlt) hx2.symm
      have ho : x ∉ KelvinInversionMeasure.outerAnnulus := fun h => hlt h.2
      simp only [source,ScalarNeumannGluing.gluedSource,piecewise_eq_of_notMem _ _ _ hi,
        exterior_laplacian_zero_outer u hgt,norm_zero,majorant,indicator_of_notMem hi,
        indicator_of_notMem ho,mul_zero,add_zero,le_refl]

theorem source_memLp {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    MemLp (source u) 3 (volume : Measure Domain) :=
  (majorant_memLp hu).mono' (source_aestronglyMeasurable hu) (source_le_majorant hu)

theorem profile_eLpNorm_le {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (profile u) 3 (domainMeasure (ball (0 : Domain) 1)) ≤
      eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))+
        eLpNorm (fderiv ℝ u) 3 (domainMeasure (ball (0 : Domain) 1))+
          eLpNorm u 3 (domainMeasure (ball (0 : Domain) 1)) := by
  let μ := domainMeasure (ball (0 : Domain) 1)
  let fL := fun x : Domain => ‖laplacian u x‖
  let fD := fun x : Domain => ‖fderiv ℝ u x‖
  let fU := fun x : Domain => ‖u x‖
  have h := (eLpNorm_add_le (f := fL+fD) (g := fU) (μ := μ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans
      (add_le_add (eLpNorm_add_le (f := fL) (g := fD) (μ := μ)
        (by norm_num : (1 : ℝ≥0∞) ≤ 3)) le_rfl)
  unfold profile
  simpa only [fL, fD, fU, μ, Pi.add_def,
    eLpNorm_norm _ (continuous_memLp_ball (smooth_laplacian hu).continuous).aestronglyMeasurable,
    eLpNorm_norm _ (continuous_memLp_ball (hu.continuous_fderiv (by simp))).aestronglyMeasurable,
    eLpNorm_norm _ (continuous_memLp_ball hu.continuous).aestronglyMeasurable] using h

private theorem composition_factor_le :
    (256 : ℝ≥0∞)^((1/(3 : ℝ≥0∞)).toReal) ≤ 256 := by
  calc
    _ ≤ (256 : ℝ≥0∞)^(1 : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [ENNReal.toReal_div])
    _ = _ := ENNReal.rpow_one _

theorem source_eLpNorm_le {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (source u) 3 (volume : Measure Domain) ≤ ENNReal.ofReal constant*
      (eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))+
        eLpNorm (fderiv ℝ u) 3 (domainMeasure (ball (0 : Domain) 1))+
          eLpNorm u 3 (domainMeasure (ball (0 : Domain) 1))) := by
  let A : Domain → ℝ := (ball (0 : Domain) 1).indicator (fun x => ‖laplacian u x‖)
  let B : Domain → ℝ := KelvinInversionMeasure.outerAnnulus.indicator (fun x => profile u (inversion x))
  have hA : MemLp A 3 (volume : Measure Domain) :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
      (continuous_memLp_ball (smooth_laplacian hu).continuous).norm
  have hcomp : MemLp (fun x => profile u (inversion x)) 3
      (volume.restrict KelvinInversionMeasure.outerAnnulus) := by
    rw [inversion_eq]
    exact KelvinInversionMeasure.memLp_comp_of_ball (profile_memLp hu)
  have hB : MemLp B 3 (volume : Measure Domain) :=
    (memLp_indicator_iff_restrict KelvinInversionMeasure.measurableSet_outerAnnulus.nullMeasurableSet).mpr hcomp
  have hcompBound : eLpNorm (fun x => profile u (inversion x)) 3
      (volume.restrict KelvinInversionMeasure.outerAnnulus) ≤
      256*eLpNorm (profile u) 3 (domainMeasure (ball (0 : Domain) 1)) := by
    have h := KelvinInversionMeasure.eLpNorm_comp_le_ball (p := 3) (profile_memLp hu).aestronglyMeasurable
    dsimp only [KelvinInversionMeasure.inversion] at h
    rw [← inversion_eq] at h
    exact h.trans (mul_le_mul_left composition_factor_le _)
  have hcoef : ‖coefficient‖ₑ = ENNReal.ofReal coefficient := by
    rw [← ofReal_norm,Real.norm_of_nonneg coefficient_pos.le]
  have hconst : ENNReal.ofReal constant = 1+256*ENNReal.ofReal coefficient := by
    rw [constant,ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) coefficient_pos.le),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_one]
    norm_num
  let L := eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))
  let D := eLpNorm (fderiv ℝ u) 3 (domainMeasure (ball (0 : Domain) 1))
  let U := eLpNorm u 3 (domainMeasure (ball (0 : Domain) 1))
  have hL : L ≤ L+D+U := (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ D from bot_le)).trans (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ U from bot_le))
  calc
    _ ≤ eLpNorm (majorant u) 3 volume := eLpNorm_mono_ae_real (source_aestronglyMeasurable hu) (source_le_majorant hu)
    _ = eLpNorm (A+coefficient • B) 3 volume := rfl
    _ ≤ eLpNorm A 3 volume+eLpNorm (coefficient • B) 3 volume :=
      eLpNorm_add_le (by norm_num)
    _ = L+ENNReal.ofReal coefficient*eLpNorm (fun x => profile u (inversion x)) 3
        (volume.restrict KelvinInversionMeasure.outerAnnulus) := by
      rw [eLpNorm_const_smul,hcoef]
      dsimp only [A,B,L]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict KelvinInversionMeasure.measurableSet_outerAnnulus.nullMeasurableSet,
        eLpNorm_norm (μ := volume.restrict (ball (0 : Domain) 1)) _
          (continuous_memLp_ball (smooth_laplacian hu).continuous).aestronglyMeasurable]
      rfl
    _ ≤ L+ENNReal.ofReal coefficient*(256*(L+D+U)) := by
      apply add_le_add_right
      apply mul_le_mul_right
      exact hcompBound.trans (mul_le_mul_right (profile_eLpNorm_le hu) _)
    _ ≤ (L+D+U)+ENNReal.ofReal coefficient*(256*(L+D+U)) := add_le_add_left hL _
    _ = _ := by rw [hconst]; ring

def sourceThree (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Lp ℝ 3 (volume : Measure Domain) := (source_memLp hu).toLp (source u)

theorem sourceThree_ae (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    sourceThree u hu =ᵐ[volume] source u := MemLp.coeFn_toLp _

theorem norm_sourceThree_le (u : Domain → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ‖sourceThree u hu‖ ≤ constant*
      ((eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1))).toReal+
        (eLpNorm (fderiv ℝ u) 3 (domainMeasure (ball (0 : Domain) 1))).toReal+
          (eLpNorm u 3 (domainMeasure (ball (0 : Domain) 1))).toReal) := by
  have hL := (continuous_memLp_ball (smooth_laplacian hu).continuous).eLpNorm_ne_top
  have hD := (continuous_memLp_ball (hu.continuous_fderiv (by simp))).eLpNorm_ne_top
  have hU := (continuous_memLp_ball hu.continuous).eLpNorm_ne_top
  have hs := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hL,hD⟩,hU⟩
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) (source_eLpNorm_le hu)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal constant_pos.le,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hL,hD⟩) hU,ENNReal.toReal_add hL hD] at hb
  rw [sourceThree,Lp.norm_toLp]
  exact hb

end
end YangMillsUniqueness.Spatial.KelvinBallSourceEstimate
