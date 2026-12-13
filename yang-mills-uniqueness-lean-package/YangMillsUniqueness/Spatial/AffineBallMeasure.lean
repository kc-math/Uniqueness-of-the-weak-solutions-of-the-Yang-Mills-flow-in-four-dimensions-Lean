import YangMillsUniqueness.Spatial.WeakGradientDilation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Actual affine transport between a unit ball and an arbitrary four-ball -/

namespace YangMillsUniqueness.Spatial.AffineBallLp
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

def forward (c : Domain) (r : ℝ) (y : Domain) : Domain := c+r • y
def backward (c : Domain) (r : ℝ) (x : Domain) : Domain := r⁻¹ • (x-c)

theorem continuous_forward (c : Domain) (r : ℝ) : Continuous (forward c r) := by
  unfold forward
  fun_prop
theorem continuous_backward (c : Domain) (r : ℝ) : Continuous (backward c r) := by
  unfold backward
  fun_prop

theorem backward_forward (c : Domain) {r : ℝ} (hr : 0 < r) (y : Domain) :
    backward c r (forward c r y)=y := by simp [backward,forward,smul_smul,hr.ne']

theorem forward_backward (c : Domain) {r : ℝ} (hr : 0 < r) (x : Domain) :
    forward c r (backward c r x)=x := by simp [forward,backward,smul_smul,hr.ne']

def homeomorph (c : Domain) {r : ℝ} (hr : 0 < r) : Domain ≃ₜ Domain where
  toFun := forward c r
  invFun := backward c r
  left_inv := backward_forward c hr
  right_inv := forward_backward c hr
  continuous_toFun := continuous_forward c r
  continuous_invFun := continuous_backward c r

@[simp] theorem homeomorph_apply (c : Domain) {r : ℝ} (hr : 0 < r) (y : Domain) :
    homeomorph c hr y=forward c r y := rfl
@[simp] theorem homeomorph_symm_apply (c : Domain) {r : ℝ} (hr : 0 < r) (x : Domain) :
    (homeomorph c hr).symm x=backward c r x := rfl

theorem forward_mem_ball (c : Domain) {r : ℝ} (hr : 0 < r) (y : Domain) :
    forward c r y ∈ ball c r ↔ y ∈ ball (0 : Domain) 1 := by
  simp only [forward,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,sub_zero]
  simpa only [mul_one] using (mul_lt_mul_iff_right₀ hr : r*‖y‖<r*1 ↔ ‖y‖<1)

theorem backward_mem_ball (c : Domain) {r : ℝ} (hr : 0 < r) (x : Domain) :
    backward c r x ∈ ball (0 : Domain) 1 ↔ x ∈ ball c r := by
  have h := forward_mem_ball c hr (backward c r x)
  rw [forward_backward c hr] at h
  exact h.symm

theorem map_forward_volume (c : Domain) {r : ℝ} (hr : 0 < r) :
    Measure.map (forward c r) (volume : Measure Domain)=ENNReal.ofReal (r⁻¹^4) • volume := by
  have he : forward c r=(fun x : Domain => c+x) ∘ (fun x : Domain => r • x) := rfl
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),Measure.map_addHaar_smul volume hr.ne',
    Measure.map_smul _ (show AEMeasurable (fun x : Domain => c+x) volume from
      (continuous_const.add continuous_id).measurable.aemeasurable),
    map_add_left_eq_self]
  congr 2
  simp [Domain,finrank_euclideanSpace,inv_pow,abs_of_pos (inv_pos.mpr (pow_pos hr 4))]

theorem map_backward_volume (c : Domain) {r : ℝ} (hr : 0 < r) :
    Measure.map (backward c r) (volume : Measure Domain)=ENNReal.ofReal (r^4) • volume := by
  have he : backward c r=(fun x : Domain => r⁻¹ • x) ∘ (fun x : Domain => x+(-c)) := by
    funext x
    simp only [backward,Function.comp_apply,sub_eq_add_neg]
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),map_add_right_eq_self,
    Measure.map_addHaar_smul volume (inv_ne_zero hr.ne')]
  congr 2
  simp [Domain,finrank_euclideanSpace,inv_pow,abs_of_nonneg (pow_nonneg hr.le 4)]

theorem map_forward (c : Domain) {r : ℝ} (hr : 0 < r) :
    Measure.map (forward c r) (domainMeasure (ball (0 : Domain) 1)) =
      ENNReal.ofReal (r⁻¹^4) • domainMeasure (ball c r) := by
  have h := Measure.restrict_map (μ := (volume : Measure Domain)) (homeomorph c hr).measurable (measurableSet_ball : MeasurableSet (ball c r))
  have he : forward c r ⁻¹' ball c r=ball (0 : Domain) 1 := Set.ext (forward_mem_ball c hr)
  change (Measure.map (forward c r) volume).restrict (ball c r)=
    Measure.map (forward c r) (volume.restrict (forward c r ⁻¹' ball c r)) at h
  rw [he,map_forward_volume c hr,Measure.restrict_smul] at h
  exact h.symm

theorem map_backward (c : Domain) {r : ℝ} (hr : 0 < r) :
    Measure.map (backward c r) (domainMeasure (ball c r)) =
      ENNReal.ofReal (r^4) • domainMeasure (ball (0 : Domain) 1) := by
  have h := Measure.restrict_map (μ := (volume : Measure Domain)) (homeomorph c hr).symm.measurable (measurableSet_ball : MeasurableSet (ball (0 : Domain) 1))
  have he : backward c r ⁻¹' ball (0 : Domain) 1=ball c r := Set.ext (backward_mem_ball c hr)
  change (Measure.map (backward c r) volume).restrict (ball (0 : Domain) 1)=
    Measure.map (backward c r) (volume.restrict (backward c r ⁻¹' ball (0 : Domain) 1)) at h
  rw [he,map_backward_volume c hr,Measure.restrict_smul] at h
  exact h.symm

theorem quasi_forward (c : Domain) {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (forward c r) (domainMeasure (ball (0 : Domain) 1)) (domainMeasure (ball c r)) := by
  refine ⟨(homeomorph c hr).measurable,?_⟩
  rw [map_forward c hr]
  exact Measure.smul_absolutelyContinuous

theorem quasi_backward (c : Domain) {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (backward c r) (domainMeasure (ball c r)) (domainMeasure (ball (0 : Domain) 1)) := by
  refine ⟨(homeomorph c hr).symm.measurable,?_⟩
  rw [map_backward c hr]
  exact Measure.smul_absolutelyContinuous

theorem ae_forward (c : Domain) {r : ℝ} (hr : 0 < r) {P : Domain → Prop}
    (h : ∀ᵐ x ∂domainMeasure (ball c r), P x) :
    ∀ᵐ y ∂domainMeasure (ball (0 : Domain) 1), P (forward c r y) := (quasi_forward c hr).ae h

theorem ae_backward (c : Domain) {r : ℝ} (hr : 0 < r) {P : Domain → Prop}
    (h : ∀ᵐ y ∂domainMeasure (ball (0 : Domain) 1), P y) :
    ∀ᵐ x ∂domainMeasure (ball c r), P (backward c r x) := (quasi_backward c hr).ae h

variable {V : Type*} [NormedAddCommGroup V]

theorem memLp_comp_forward (c : Domain) {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} {f : Domain → V}
    (hf : MemLp f p (domainMeasure (ball c r))) :
    MemLp (f ∘ forward c r) p (domainMeasure (ball (0 : Domain) 1)) := by
  apply MemLp.comp_of_map _ (homeomorph c hr).measurable.aemeasurable
  change MemLp f p (Measure.map (forward c r) (domainMeasure (ball (0 : Domain) 1)))
  rw [map_forward c hr]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem memLp_comp_backward (c : Domain) {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} {f : Domain → V}
    (hf : MemLp f p (domainMeasure (ball (0 : Domain) 1))) :
    MemLp (f ∘ backward c r) p (domainMeasure (ball c r)) := by
  apply MemLp.comp_of_map _ (homeomorph c hr).symm.measurable.aemeasurable
  change MemLp f p (Measure.map (backward c r) (domainMeasure (ball c r)))
  rw [map_backward c hr]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem integrable_comp_forward (c : Domain) {r : ℝ} (hr : 0 < r) {f : Domain → V}
    (hf : Integrable f (domainMeasure (ball c r))) :
    Integrable (f ∘ forward c r) (domainMeasure (ball (0 : Domain) 1)) := by
  apply Integrable.comp_measurable _ (homeomorph c hr).measurable
  change Integrable f (Measure.map (forward c r) (domainMeasure (ball (0 : Domain) 1)))
  rw [map_forward c hr]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem integrable_comp_backward (c : Domain) {r : ℝ} (hr : 0 < r) {f : Domain → V}
    (hf : Integrable f (domainMeasure (ball (0 : Domain) 1))) :
    Integrable (f ∘ backward c r) (domainMeasure (ball c r)) := by
  apply Integrable.comp_measurable _ (homeomorph c hr).symm.measurable
  change Integrable f (Measure.map (backward c r) (domainMeasure (ball c r)))
  rw [map_backward c hr]
  exact hf.smul_measure ENNReal.ofReal_ne_top

variable [NormedSpace ℝ V]

theorem integral_forward (c : Domain) {r : ℝ} (hr : 0 < r) (f : Domain → V) :
    (∫ y, f (forward c r y) ∂domainMeasure (ball (0 : Domain) 1)) =
      (r⁻¹^4) • ∫ x, f x ∂domainMeasure (ball c r) := by
  change (∫ y, f ((homeomorph c hr).toMeasurableEquiv y) ∂domainMeasure (ball (0 : Domain) 1)) = _
  rw [← integral_map_equiv (homeomorph c hr).toMeasurableEquiv f]
  change (∫ x, f x ∂Measure.map (forward c r) (domainMeasure (ball (0 : Domain) 1))) = _
  rw [map_forward c hr,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]

theorem integral_backward (c : Domain) {r : ℝ} (hr : 0 < r) (f : Domain → V) :
    (∫ x, f (backward c r x) ∂domainMeasure (ball c r)) =
      (r^4) • ∫ y, f y ∂domainMeasure (ball (0 : Domain) 1) := by
  change (∫ x, f ((homeomorph c hr).symm.toMeasurableEquiv x) ∂domainMeasure (ball c r)) = _
  rw [← integral_map_equiv (homeomorph c hr).symm.toMeasurableEquiv f]
  change (∫ y, f y ∂Measure.map (backward c r) (domainMeasure (ball c r))) = _
  rw [map_backward c hr,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]

end
end YangMillsUniqueness.Spatial.AffineBallLp
