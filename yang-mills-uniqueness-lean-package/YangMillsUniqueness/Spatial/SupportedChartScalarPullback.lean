import YangMillsUniqueness.Spatial.C2ChartCoefficients
import YangMillsUniqueness.Spatial.CompactPatchSmoothExtension
import YangMillsUniqueness.Spatial.WeakCutoff

/-! A physical compact scalar supported in an actual chart image has a
globally smooth supported pullback. Only the chart-source composition is
used as a smooth function; an auxiliary cutoff constructs the extension. -/

namespace YangMillsUniqueness.Spatial.SupportedChartScalarPullback
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable (w : C2ChartCoefficients.Window2) {φ : Domain → ℝ}

def compactSet (φ : Domain → ℝ) : Set Domain := w.chart.symm '' tsupport φ

theorem compactSet_subset (hφimage : tsupport φ⊆w.toWindow.image) :
    compactSet w φ⊆w.U := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hφimage hx
  simpa only [w.chart.left_inv (w.patch_source hy)] using hy

theorem compactSet_source (hφimage : tsupport φ⊆w.toWindow.image) :
    compactSet w φ⊆w.chart.source :=
  (compactSet_subset w hφimage).trans w.patch_source

theorem compactSet_compact (hsφ : HasCompactSupport φ)
    (hφimage : tsupport φ⊆w.toWindow.image) : IsCompact (compactSet w φ) := by
  apply hsφ.image_of_continuousOn
  apply w.chart.symm.continuousOn.mono
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hφimage hx
  exact w.chart.map_source (w.patch_source hy)

variable (hsφ : HasCompactSupport φ) (hφimage : tsupport φ⊆w.toWindow.image)

def auxiliary : Domain → ℝ :=
  CompactPatchSmoothExtension.cutoff (compactSet_compact w hsφ hφimage)
    w.chart.open_source (compactSet_source w hφimage)

theorem auxiliary_smooth : ContDiff ℝ (⊤ : ℕ∞) (auxiliary w hsφ hφimage) :=
  CompactPatchSmoothExtension.cutoff_smooth (compactSet_compact w hsφ hφimage)
    w.chart.open_source (compactSet_source w hφimage)

theorem auxiliary_one {y : Domain} (hy : y∈compactSet w φ) :
    auxiliary w hsφ hφimage y=1 :=
  CompactPatchSmoothExtension.cutoff_one (compactSet_compact w hsφ hφimage)
    w.chart.open_source (compactSet_source w hφimage) hy

theorem auxiliary_zero_nhds {y : Domain} (hy : y∉w.chart.source) :
    ∀ᶠ z in 𝓝 y,auxiliary w hsφ hφimage z=0 :=
  CompactPatchSmoothExtension.cutoff_zero_nhds (compactSet_compact w hsφ hφimage)
    w.chart.open_source (compactSet_source w hφimage) hy

def pullback (y : Domain) : ℝ := auxiliary w hsφ hφimage y*φ (w.chart y)

theorem pullback_eq_source {y : Domain} (hy : y∈w.chart.source) :
    pullback w hsφ hφimage y=φ (w.chart y) := by
  by_cases hz : φ (w.chart y)=0
  · simp only [pullback,hz,mul_zero]
  · have hK : y∈compactSet w φ :=
      ⟨w.chart y,subset_closure (show w.chart y∈Function.support φ from hz),w.chart.left_inv hy⟩
    rw [pullback,auxiliary_one w hsφ hφimage hK,one_mul]

theorem pullback_eq {y : Domain} (hy : y∈w.U) :
    pullback w hsφ hφimage y=φ (w.chart y) :=
  pullback_eq_source w hsφ hφimage (w.patch_source hy)

theorem pullback_zero {y : Domain} (hy : y∉w.chart.source) :
    pullback w hsφ hφimage y=0 := by
  rw [pullback,(auxiliary_zero_nhds w hsφ hφimage hy).self_of_nhds,zero_mul]

theorem support_subset : Function.support (pullback w hsφ hφimage)⊆compactSet w φ := by
  intro y hy
  by_cases hys : y∈w.chart.source
  · have hz : φ (w.chart y)≠0 := by
      intro hz
      exact hy ((pullback_eq_source w hsφ hφimage hys).trans hz)
    exact ⟨w.chart y,subset_closure (show w.chart y∈Function.support φ from hz),w.chart.left_inv hys⟩
  · exact False.elim (hy (pullback_zero w hsφ hφimage hys))

theorem tsupport_subset : tsupport (pullback w hsφ hφimage)⊆compactSet w φ :=
  closure_minimal (support_subset w hsφ hφimage) (compactSet_compact w hsφ hφimage).isClosed

theorem tsupport_patch : tsupport (pullback w hsφ hφimage)⊆w.U :=
  (tsupport_subset w hsφ hφimage).trans (compactSet_subset w hφimage)

theorem hasCompactSupport : HasCompactSupport (pullback w hsφ hφimage) :=
  (compactSet_compact w hsφ hφimage).of_isClosed_subset isClosed_closure
    (tsupport_subset w hsφ hφimage)

theorem norm_le_one (hφbound : ∀ x,‖φ x‖≤1) (y : Domain) :
    ‖pullback w hsφ hφimage y‖≤1 := by
  by_cases hy : y∈w.chart.source
  · rw [pullback_eq_source w hsφ hφimage hy]
    exact hφbound _
  · rw [pullback_zero w hsφ hφimage hy,norm_zero]
    norm_num

variable (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)

include hSmooth hφ in
theorem smooth : ContDiff ℝ (⊤ : ℕ∞) (pullback w hsφ hφimage) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y∈w.chart.source
  · exact (auxiliary_smooth w hsφ hφimage).contDiffAt.mul
      ((hφ.comp_contDiffOn hSmooth).contDiffAt (w.chart.open_source.mem_nhds hy))
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [auxiliary_zero_nhds w hsφ hφimage hy] with z hz
    rw [pullback,hz,zero_mul]

def derivativeBound : ℝ := Classical.choose (WeakCutoff.exists_scalarGradient_bound
  ((smooth w hsφ hφimage hSmooth hφ).of_le (by simp))
  (hasCompactSupport w hsφ hφimage))

theorem derivativeBound_nonneg : 0≤derivativeBound w hsφ hφimage hSmooth hφ :=
  (Classical.choose_spec (WeakCutoff.exists_scalarGradient_bound
    ((smooth w hsφ hφimage hSmooth hφ).of_le (by simp))
    (hasCompactSupport w hsφ hφimage))).1

theorem derivative_le (y : Domain) :
    ‖WeakCutoff.scalarGradient (pullback w hsφ hφimage) y‖≤
      derivativeBound w hsφ hφimage hSmooth hφ :=
  (Classical.choose_spec (WeakCutoff.exists_scalarGradient_bound
    ((smooth w hsφ hφimage hSmooth hφ).of_le (by simp))
    (hasCompactSupport w hsφ hφimage))).2 y

end
end YangMillsUniqueness.Spatial.SupportedChartScalarPullback
