import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Actual annular measure estimates for unit-sphere inversion

The inversion is the literal Euclidean inversion x / ||x||^2. Its
Jacobian is computed from Mathlib's actual derivative and reflection
determinant. Change of variables therefore controls composition on the
outer annulus by the original field on the reflected inner annulus.
-/

namespace YangMillsUniqueness.Spatial.KelvinInversionMeasure
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

abbrev inversion : Domain → Domain := EuclideanGeometry.inversion (0 : Domain) 1

def innerAnnulus : Set Domain := {x | (1/2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
def outerAnnulus : Set Domain := {x | (1 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}

theorem measurableSet_innerAnnulus : MeasurableSet innerAnnulus :=
  ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet
theorem measurableSet_outerAnnulus : MeasurableSet outerAnnulus :=
  ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet

theorem measurable_inversion : Measurable inversion := by
  unfold inversion EuclideanGeometry.inversion
  fun_prop

@[simp] theorem inversion_inversion (x : Domain) : inversion (inversion x) = x :=
  EuclideanGeometry.inversion_inversion (0 : Domain) (by norm_num) x

theorem inversion_injective : Function.Injective inversion :=
  EuclideanGeometry.inversion_injective (0 : Domain) (by norm_num)

theorem norm_inversion (x : Domain) : ‖inversion x‖ = ‖x‖⁻¹ := by
  simpa only [dist_zero_right,one_pow,one_div] using
    EuclideanGeometry.dist_inversion_center (0 : Domain) x 1

theorem inversion_inner (x : Domain) (hx : x ∈ innerAnnulus) : inversion x ∈ outerAnnulus := by
  change (1/2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1 at hx
  have hn : 0 < ‖x‖ := by linarith
  change 1 < ‖inversion x‖ ∧ ‖inversion x‖ < 2
  rw [norm_inversion]
  constructor
  · exact (one_lt_inv₀ hn).mpr hx.2
  · rw [← one_div]
    apply (div_lt_iff₀ hn).mpr
    linarith

theorem inversion_outer (x : Domain) (hx : x ∈ outerAnnulus) : inversion x ∈ innerAnnulus := by
  change (1 : ℝ) < ‖x‖ ∧ ‖x‖ < 2 at hx
  have hn : 0 < ‖x‖ := by linarith
  change (1/2 : ℝ) < ‖inversion x‖ ∧ ‖inversion x‖ < 1
  rw [norm_inversion]
  constructor
  · rw [← one_div]
    apply (lt_div_iff₀ hn).mpr
    linarith
  · exact (inv_lt_one₀ hn).mpr hx.1

theorem image_inner : inversion '' innerAnnulus = outerAnnulus := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact inversion_inner y hy
  · intro hx
    exact ⟨inversion x,inversion_outer x hx,inversion_inversion x⟩

def derivative (x : Domain) : Domain →L[ℝ] Domain :=
  (‖x‖⁻¹)^2 • (((ℝ ∙ x)ᗮ).reflection : Domain →L[ℝ] Domain)

theorem hasFDerivAt_inversion {x : Domain} (hx : x ≠ 0) :
    HasFDerivAt inversion (derivative x) x := by
  simpa only [inversion,derivative,dist_zero_right,one_div,sub_zero] using
    EuclideanGeometry.hasFDerivAt_inversion (R := (1 : ℝ)) hx

theorem abs_det_derivative (x : Domain) : |(derivative x).det| = (‖x‖⁻¹)^8 := by
  change |LinearMap.det ((‖x‖⁻¹)^2 • (((ℝ ∙ x)ᗮ).reflection.toLinearMap))| = _
  rw [LinearMap.det_smul,show Module.finrank ℝ Domain = 4 by simp [Domain],
    Submodule.det_reflection]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_inv,abs_norm]
  rw [← pow_mul]

theorem jacobian_le {x : Domain} (hx : x ∈ innerAnnulus) : (‖x‖⁻¹)^8 ≤ 256 := by
  have hn : 0 < ‖x‖ := by change (1/2 : ℝ) < ‖x‖ ∧ _ at hx; linarith [hx.1]
  have hi : ‖x‖⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ hn).mpr
    change (1/2 : ℝ) < ‖x‖ ∧ _ at hx
    linarith [hx.1]
  exact (pow_le_pow_left₀ (inv_nonneg.mpr hn.le) hi 8).trans_eq (by norm_num)

theorem lintegral_comp (g : Domain → ℝ≥0∞) :
    (∫⁻ x in outerAnnulus, g (inversion x)) =
      ∫⁻ y in innerAnnulus, ENNReal.ofReal ((‖y‖⁻¹)^8)*g y := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure Domain) measurableSet_innerAnnulus
    (fun x hx => (hasFDerivAt_inversion (norm_pos_iff.mp (by
      change (1/2 : ℝ) < ‖x‖ ∧ _ at hx
      linarith [hx.1]))).hasFDerivWithinAt)
    inversion_injective.injOn (fun x => g (inversion x))
  simpa only [image_inner,abs_det_derivative,inversion_inversion] using h

theorem lintegral_comp_le (g : Domain → ℝ≥0∞) :
    (∫⁻ x in outerAnnulus, g (inversion x)) ≤ (256 : ℝ≥0∞)*(∫⁻ y in innerAnnulus, g y) := by
  rw [lintegral_comp,← lintegral_const_mul' _ _ (by norm_num)]
  apply setLIntegral_mono' measurableSet_innerAnnulus
  intro x hx
  apply mul_le_mul_left
  exact (ENNReal.ofReal_le_ofReal (jacobian_le hx)).trans_eq (by norm_num)

/-- Pushforward domination for the same actual inversion. -/
theorem map_outer_le : Measure.map inversion (volume.restrict outerAnnulus) ≤
    (256 : ℝ≥0∞) • volume.restrict innerAnnulus := by
  apply Measure.le_iff.mpr
  intro s hs
  have h := lintegral_comp_le (s.indicator (fun _ : Domain => (1 : ℝ≥0∞)))
  have he : (fun x => s.indicator (fun _ : Domain => (1 : ℝ≥0∞)) (inversion x)) =
      (inversion ⁻¹' s).indicator (fun _ : Domain => (1 : ℝ≥0∞)) := rfl
  rw [he,lintegral_indicator (measurable_inversion hs),lintegral_const,one_mul,
    lintegral_indicator hs,lintegral_const,one_mul] at h
  rw [Measure.map_apply measurable_inversion hs]
  simpa only [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] using h

variable {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}

theorem memLp_comp {q : Domain → V} (hq : MemLp q p (volume.restrict innerAnnulus)) :
    MemLp (fun x => q (inversion x)) p (volume.restrict outerAnnulus) := by
  have hm := hq.of_measure_le_smul (by norm_num : (256 : ℝ≥0∞) ≠ ∞) map_outer_le
  exact hm.comp_of_map measurable_inversion.aemeasurable

theorem eLpNorm_comp_le {q : Domain → V}
    (hq : AEStronglyMeasurable q (volume.restrict innerAnnulus)) :
    eLpNorm (fun x => q (inversion x)) p (volume.restrict outerAnnulus) ≤
      (256 : ℝ≥0∞)^((1/p).toReal)*eLpNorm q p (volume.restrict innerAnnulus) := by
  have hm : AEStronglyMeasurable q (Measure.map inversion (volume.restrict outerAnnulus)) :=
    hq.mono_ac (Measure.absolutelyContinuous_of_le_smul map_outer_le)
  calc
    _ = eLpNorm q p (Measure.map inversion (volume.restrict outerAnnulus)) :=
      (eLpNorm_map_measure hm measurable_inversion.aemeasurable).symm
    _ ≤ _ := (eLpNorm_mono_measure q map_outer_le).trans_eq
      (eLpNorm_smul_measure_of_ne_zero (by norm_num) q p (volume.restrict innerAnnulus))

theorem innerAnnulus_subset_ball : innerAnnulus ⊆ ball (0 : Domain) 1 :=
  fun _ hx => by simpa only [mem_ball,dist_zero_right] using hx.2

theorem memLp_comp_of_ball {q : Domain → V} (hq : MemLp q p (domainMeasure (ball (0 : Domain) 1))) :
    MemLp (fun x => q (inversion x)) p (volume.restrict outerAnnulus) := by
  apply memLp_comp
  exact hq.mono_measure (Measure.restrict_mono innerAnnulus_subset_ball le_rfl)

theorem eLpNorm_comp_le_ball {q : Domain → V}
    (hq : AEStronglyMeasurable q (domainMeasure (ball (0 : Domain) 1))) :
    eLpNorm (fun x => q (inversion x)) p (volume.restrict outerAnnulus) ≤
      (256 : ℝ≥0∞)^((1/p).toReal)*eLpNorm q p (domainMeasure (ball (0 : Domain) 1)) := by
  exact (eLpNorm_comp_le (hq.mono_measure (Measure.restrict_mono innerAnnulus_subset_ball le_rfl))).trans
    (mul_le_mul_right (eLpNorm_mono_measure q (Measure.restrict_mono innerAnnulus_subset_ball le_rfl)) _)

end
end YangMillsUniqueness.Spatial.KelvinInversionMeasure
