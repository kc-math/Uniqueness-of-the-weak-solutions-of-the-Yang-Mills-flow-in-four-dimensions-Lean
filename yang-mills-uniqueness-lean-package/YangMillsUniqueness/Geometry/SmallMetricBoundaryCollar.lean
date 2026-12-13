import YangMillsUniqueness.Geometry.MetricBoundaryCollarField
import YangMillsUniqueness.Spatial.CompactParameterDerivatives

/-! Automatic small-scale construction of the actual compact collar
diffeomorphism. Smooth coefficients equal to identity at the center give
small first and second derivatives of its actual correction. The global
inverse, its smoothness and ball preservation are derived. -/

namespace YangMillsUniqueness.Geometry.SmallMetricBoundaryCollar
noncomputable section
open Set Metric Filter Spatial Spatial.WeakCoulombAlignment
open MetricRadialTransverse RadialBoundaryCollar
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 2400000

def correction (B : Coefficients) (r : ℝ) (y : Domain) : Domain :=
  MetricBoundaryCollarField.correction B (r,y)

def map (B : Coefficients) (r : ℝ) (y : Domain) : Domain := y+correction B r y

theorem eventually_first_small (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (h0 : ∀ i j, B i j 0=if i=j then 1 else 0) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y, ‖fderiv ℝ (correction B r) y‖<ε := by
  have he := CompactParameterDerivatives.eventually_first_small (F := correction B) (isCompact_closedBall (0 : Domain) 2)
    (fun y _hy => MetricBoundaryCollarField.correction_smooth_at_zero B hB h0 y)
    (MetricBoundaryCollarField.correction_zero_parameter B h0) hε
  filter_upwards [he] with r hr y
  by_cases hy : y ∈ closedBall (0 : Domain) 2
  · exact hr y hy
  · change ‖fderiv ℝ (fun x => MetricBoundaryCollarField.correction B (r,x)) y‖<ε
    rw [MetricBoundaryCollarField.fderiv_zero_outside_two B r hy,norm_zero]
    exact hε

theorem eventually_second_small_on_ball (B : Coefficients)
    (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (h0 : ∀ i j, B i j 0=if i=j then 1 else 0) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ closedBall (0 : Domain) 2,
      ‖fderiv ℝ (fderiv ℝ (correction B r)) y‖<ε :=
  CompactParameterDerivatives.eventually_second_small (F := correction B) (isCompact_closedBall (0 : Domain) 2)
    (fun y _hy => MetricBoundaryCollarField.correction_smooth_at_zero B hB h0 y)
    (MetricBoundaryCollarField.correction_zero_parameter B h0) hε

structure Data (B : Coefficients) where
  radius : ℝ
  positive : 0<radius
  smooth : ∀ r, |r|<radius → ContDiff ℝ (⊤ : ℕ∞) (correction B r)
  small : ∀ r, |r|<radius → ∀ y, ‖fderiv ℝ (correction B r) y‖₊ ≤ (1/2 : ℝ≥0)

theorem nonempty_data (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (h0 : ∀ i j, B i j 0=if i=j then 1 else 0) : Nonempty (Data B) := by
  have he := (MetricBoundaryCollarField.eventually_correction_smooth B hB h0).and
    (eventually_first_small B hB h0 (by norm_num : (0 : ℝ)<1/2))
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨⟨R,hR,fun r hr => (h ?_).1,fun r hr y => ?_⟩⟩
  · simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hr
  · have hb : r ∈ ball (0 : ℝ) R := by
      simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hr
    exact_mod_cast ((h hb).2 y).le

variable {B : Coefficients} (d : Data B) (r : ℝ) (hr : |r|<d.radius)

include d hr in
theorem approximation : ApproximatesLinearOn (map B r)
    (ContinuousLinearEquiv.refl ℝ Domain).toContinuousLinearMap univ (1/2 : ℝ≥0) := by
  have hl := lipschitzWith_of_nnnorm_fderiv_le ((d.smooth r hr).differentiable (by norm_num)) (d.small r hr)
  have he : (fun x => map B r x-(ContinuousLinearEquiv.refl ℝ Domain) x)=correction B r := by
    funext x
    simp [map]
  exact (he ▸ hl).lipschitzOnWith.approximatesLinearOn

def homeomorph : Domain ≃ₜ Domain := (approximation d r hr).toHomeomorph (map B r) (Or.inr (by norm_num))

theorem homeomorph_apply (y : Domain) : homeomorph d r hr y=map B r y := rfl

def derivativeEquiv (y : Domain) : Domain ≃L[ℝ] Domain :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub (-fderiv ℝ (correction B r) y) (by
    rw [norm_neg]
    have h : ‖fderiv ℝ (correction B r) y‖ ≤ (1/2 : ℝ) := by exact_mod_cast d.small r hr y
    linarith))

theorem hasFDerivAt_equiv (y : Domain) :
    HasFDerivAt (map B r) (derivativeEquiv d r hr y).toContinuousLinearMap y := by
  convert (hasFDerivAt_id (𝕜 := ℝ) y).add ((d.smooth r hr).differentiable (by norm_num) y).hasFDerivAt using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    change w-(-fderiv ℝ (correction B r) y w)=_
    simp

include d hr in
theorem map_smooth : ContDiff ℝ (⊤ : ℕ∞) (map B r) := contDiff_id.add (d.smooth r hr)

theorem inverse_smooth : ContDiff ℝ (⊤ : ℕ∞) (homeomorph d r hr).symm :=
  Homeomorph.contDiff_symm _ (hasFDerivAt_equiv d r hr) (map_smooth d r hr)

theorem map_zero : map B r 0=0 := by
  simp only [map,correction,MetricBoundaryCollarField.correction_zero_inner B r (by simp : ‖(0 : Domain)‖≤1/2),add_zero]

theorem map_sphere {y : Domain} (hy : ‖y‖=1) : map B r y=y := by
  simp only [map,correction,MetricBoundaryCollarField.correction_zero_sphere B r hy,add_zero]

theorem image_ball : (homeomorph d r hr) '' ball (0 : Domain) 1=ball 0 1 := by
  let H := homeomorph d r hr
  have h0 : H 0=0 := map_zero r
  have hs : ∀ y, ‖y‖=1 → H y=y := fun _y hy => map_sphere r hy
  have hi0 : H.symm 0=0 := by apply H.injective; rw [H.apply_symm_apply,h0]
  have his : ∀ y, ‖y‖=1 → H.symm y=y := by
    intro y hy
    apply H.injective
    rw [H.apply_symm_apply,hs y hy]
  apply Subset.antisymm
  · exact (RadialBoundaryDiffeomorphism.mapsTo_ball_of_sphere_fixed H.continuous H.injective h0 hs).image_subset
  · intro y hy
    exact ⟨H.symm y,RadialBoundaryDiffeomorphism.mapsTo_ball_of_sphere_fixed H.symm.continuous H.symm.injective hi0 his hy,
      H.apply_symm_apply y⟩

end
end YangMillsUniqueness.Geometry.SmallMetricBoundaryCollar
