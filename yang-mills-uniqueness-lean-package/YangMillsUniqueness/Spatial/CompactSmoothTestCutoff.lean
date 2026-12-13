import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization

/-! Every actual compactly supported smooth local array can be written
as a scalar cutoff times itself, with a compact smooth cutoff inside the
same open domain. The differentiated product is exactly the original
derivative; no cutoff derivative is discarded. -/

namespace YangMillsUniqueness.Spatial.CompactSmoothTestCutoff
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ContDiff Topology Manifold
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1200000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exists_cutoff {U : Set Domain} (hU : IsOpen U) (f : Domain → V)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) :
    ∃ η : Domain → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (∀ x, η x ∈ Icc 0 1) ∧ (∀ x, η x • f x = f x) := by
  obtain ⟨W,hW,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hc hU hs
  have hK : tsupport f ⊆ interior (closure W) :=
    hKW.trans (hW.subset_interior_iff.mpr subset_closure)
  obtain ⟨η,hηone,hηzero,hηrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ Domain) (isClosed_tsupport f) hK (n := ⊤)
  have hηs : tsupport (η : Domain → ℝ) ⊆ closure W := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hxW
    exact hx (hηzero x hxW)
  refine ⟨η,η.contMDiff.contDiff,hWc.of_isClosed_subset (isClosed_tsupport _) hηs,hηs.trans hWU,hηrange,?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · rw [hηone.self_of_nhdsSet x hx,one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]

theorem derivative_cutoff_eq {η : Domain → ℝ} {f : Domain → V}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (he : ∀ x, η x • f x = f x) (x v : Domain) :
    fderiv ℝ η x v • f x+η x • fderiv ℝ f x v = fderiv ℝ f x v := by
  have heq : η • f = f := funext he
  have hd := congrArg (fun q : Domain → V => fderiv ℝ q x v) heq
  rw [fderiv_smul (hη.differentiable (by simp) x) (hf.differentiable (by simp) x)] at hd
  simpa only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,add_comm] using hd

end
end YangMillsUniqueness.Spatial.CompactSmoothTestCutoff
