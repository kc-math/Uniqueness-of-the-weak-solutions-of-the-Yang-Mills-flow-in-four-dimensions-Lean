import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import YangMillsUniqueness.Spatial.RadialCollarMaps
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Volume distortion for the radial collar extension

Hausdorff measure and uniqueness of Haar measure turn an actual inverse
Lipschitz estimate into a pullback measure bound. All constants are
independent of the ball radius. No volume distortion estimate is assumed.
-/

namespace YangMillsUniqueness.Spatial.RadialCollarVolume

noncomputable section
open MeasureTheory Measure Set Metric Geometry
open WeakCoulombAlignment
open RadialCollarMaps
open scoped ENNReal NNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

/-- A Lipschitz map on any subset of Euclidean four-space expands its
outer volume by at most the fourth power of its Lipschitz constant. -/
theorem volume_image_le {f : Domain → Domain} {s : Set Domain} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ 4 * volume s := by
  let H : Measure Domain := Measure.hausdorffMeasure (Module.finrank ℝ Domain)
  let c : ℝ≥0 := Measure.addHaarScalarFactor H volume
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure H volume
  have he : H = c • volume := Measure.isAddLeftInvariant_eq_smul H volume
  have hh := hf.hausdorffMeasure_image_le
    (show 0 ≤ (Module.finrank ℝ Domain : ℝ) by positivity)
  have hn : Module.finrank ℝ Domain = 4 := by simp [Domain]
  change H (f '' s) ≤ (K : ℝ≥0∞) ^ (Module.finrank ℝ Domain : ℝ) * H s at hh
  rw [he, Measure.smul_apply, Measure.smul_apply, hn, ENNReal.rpow_natCast] at hh
  change (c : ℝ≥0∞) * volume (f '' s) ≤
    (K : ℝ≥0∞) ^ 4 * ((c : ℝ≥0∞) * volume s) at hh
  rw [mul_left_comm] at hh
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hc.ne') ENNReal.coe_ne_top).mp hh

/-- A measurable map with an actual Lipschitz left inverse on its image
has a controlled pushforward of the restricted Euclidean measure. -/
theorem map_restrict_le_of_lipschitz_leftInverse
    {f g : Domain → Domain} {s t : Set Domain} {K : ℝ≥0}
    (hf : Measurable f)
    (hgf : LeftInvOn g f s) (hg : LipschitzOnWith K g (f '' s))
    (hft : MapsTo f s t) :
    Measure.map f (volume.restrict s) ≤
      ((K : ℝ≥0∞) ^ 4) • volume.restrict t := by
  apply Measure.le_iff.mpr
  intro u hu
  rw [Measure.map_apply hf hu, Measure.restrict_apply (hf hu),
    Measure.smul_apply, Measure.restrict_apply hu]
  change volume (f ⁻¹' u ∩ s) ≤ (K : ℝ≥0∞) ^ 4 * volume (u ∩ t)
  have hi : f '' (f ⁻¹' u ∩ s) ⊆ f '' s := image_mono inter_subset_right
  calc
    volume (f ⁻¹' u ∩ s) = volume (g '' (f '' (f ⁻¹' u ∩ s))) := by
      rw [hgf.image_image' inter_subset_right]
    _ ≤ (K : ℝ≥0∞) ^ 4 * volume (f '' (f ⁻¹' u ∩ s)) := volume_image_le (hg.mono hi)
    _ ≤ (K : ℝ≥0∞) ^ 4 * volume (u ∩ t) := by
      gcongr
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx.1, hft hx.2⟩

/-- The normalization map has a quantitative difference bound away from
zero. This elementary estimate does not require a convex annulus. -/
theorem norm_normalize_sub_le (x y : Domain) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ (2 / ‖x‖) * ‖x - y‖ := by
  have he : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  have hi : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
    field_simp
  have hs : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
    rw [hi, abs_div, abs_mul, abs_of_pos hx, abs_of_pos hy]
    field_simp
  rw [he]
  calc
    ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤
        ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| / ‖x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx), hs]
    _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x - y‖ / ‖x‖ := by
      gcongr
      simpa only [norm_sub_rev] using abs_norm_sub_norm_le y x
    _ = (2 / ‖x‖) * ‖x - y‖ := by ring

/-- The inverse radial maps, whose slopes lie between zero and one, are
9-Lipschitz outside the half-radius ball. The region need not be convex. -/
theorem radialMap_lipschitzOn_outer (x₀ : Domain) {r c : ℝ}
    (hr : 0 < r) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    LipschitzOnWith 9 (radialMap x₀ r c) {x | r / 2 ≤ ‖x - x₀‖} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxp : 0 < ‖x - x₀‖ := (half_pos hr).trans_le hx
  have hyp : 0 < ‖y - x₀‖ := (half_pos hr).trans_le hy
  have hquot : 2 / ‖x - x₀‖ ≤ 4 / r := by
    calc
      2 / ‖x - x₀‖ ≤ 2 / (r / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (half_pos hr) hx
      _ = 4 / r := by ring
  have hunit : ‖‖x - x₀‖⁻¹ • (x - x₀) - ‖y - x₀‖⁻¹ • (y - x₀)‖ ≤
      (4 / r) * ‖x - y‖ := by
    have h := norm_normalize_sub_le (x - x₀) (y - x₀) hxp hyp
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right hquot (norm_nonneg _))
  have he : radialMap x₀ r c x - radialMap x₀ r c y =
      ((c + 1) * r) •
        (‖x - x₀‖⁻¹ • (x - x₀) - ‖y - x₀‖⁻¹ • (y - x₀)) - c • (x - y) := by
    simp only [radialMap, div_eq_mul_inv, sub_smul, mul_smul, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, he]
  change _ ≤ 9 * ‖x - y‖
  calc
    ‖((c + 1) * r) •
        (‖x - x₀‖⁻¹ • (x - x₀) - ‖y - x₀‖⁻¹ • (y - x₀)) - c • (x - y)‖
      ≤ ((c + 1) * r) *
        ‖‖x - x₀‖⁻¹ • (x - x₀) - ‖y - x₀‖⁻¹ • (y - x₀)‖ + c * ‖x - y‖ := by
          apply (norm_sub_le _ _).trans_eq
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg hc₀]
    _ ≤ ((c + 1) * r) * ((4 / r) * ‖x - y‖) + c * ‖x - y‖ := by gcongr
    _ ≤ (2 * r) * ((4 / r) * ‖x - y‖) + 1 * ‖x - y‖ := by gcongr; linarith
    _ = 9 * ‖x - y‖ := by field_simp; ring

/-- The strict outer collar used in the compact extension. -/
def collar (x₀ : Domain) (r : ℝ) : Set Domain :=
  {x | r < ‖x - x₀‖ ∧ ‖x - x₀‖ < 5 * r / 4}

theorem isOpen_collar (x₀ : Domain) (r : ℝ) : IsOpen (collar x₀ r) :=
  (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).inter
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const)

theorem measurableSet_collar (x₀ : Domain) (r : ℝ) : MeasurableSet (collar x₀ r) :=
  (isOpen_collar x₀ r).measurableSet

/-- Actual radius-independent pullback control for either collar map,
and in fact for every real reflection slope between one and two. -/
theorem map_radialMap_collar_le (x₀ : Domain) {r k : ℝ} (hr : 0 < r)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    Measure.map (radialMap x₀ r k) (volume.restrict (collar x₀ r)) ≤
      (6561 : ℝ≥0∞) • volume.restrict (ball x₀ r) := by
  have hkp : 0 < k := by linarith
  have hleft : LeftInvOn (radialMap x₀ r (1 / k)) (radialMap x₀ r k) (collar x₀ r) := by
    intro x hx
    have hne : x ≠ x₀ := by
      intro he
      simp only [collar, mem_ofPred_eq, he, sub_self, norm_zero] at hx
      linarith [hx.1]
    apply radialMap_inverse x₀ hkp.ne' hne
    have hb := collar_radius_bounds x₀ hr hk₁ hk₂ hx.1.le hx.2.le
    have hpos : 0 ≤ (k + 1) * r - k * ‖x - x₀‖ := by
      nlinarith [hx.1, hx.2,
        mul_nonneg (sub_nonneg.mpr hk₂) (sub_nonneg.mpr hx.1.le)]
    rw [norm_radialMap_sub x₀ hne hpos] at hb
    linarith [hb.1]
  have himage : radialMap x₀ r k '' collar x₀ r ⊆ {x | r / 2 ≤ ‖x - x₀‖} := by
    rintro _ ⟨x, hx, rfl⟩
    exact (collar_radius_bounds x₀ hr hk₁ hk₂ hx.1.le hx.2.le).1
  have hLip := (radialMap_lipschitzOn_outer x₀ hr (one_div_nonneg.mpr hkp.le)
    ((div_le_one hkp).mpr hk₁)).mono himage
  have hinto : MapsTo (radialMap x₀ r k) (collar x₀ r) (ball x₀ r) := by
    intro x hx
    exact radialMap_mem_ball x₀ hr hk₁ hk₂ hx.1 hx.2.le
  convert map_restrict_le_of_lipschitz_leftInverse
    (measurable_radialMap x₀ r k) hleft hLip hinto using 1; norm_num

/-- The corresponding nonnegative integral estimate uses the actual
radial map and arbitrary measurable nonnegative extended-real data. -/
theorem lintegral_radialMap_collar_le (x₀ : Domain) {r k : ℝ} (hr : 0 < r)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) {g : Domain → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in collar x₀ r, g (radialMap x₀ r k x)) ≤
      6561 * ∫⁻ x in ball x₀ r, g x := by
  rw [← lintegral_map hg (measurable_radialMap x₀ r k)]
  apply (lintegral_mono' (map_radialMap_collar_le x₀ hr hk₁ hk₂) le_rfl).trans_eq
  rw [lintegral_smul_measure, smul_eq_mul]

end
end YangMillsUniqueness.Spatial.RadialCollarVolume
