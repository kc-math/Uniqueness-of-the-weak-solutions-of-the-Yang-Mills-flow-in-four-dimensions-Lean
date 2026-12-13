import YangMillsUniqueness.Spatial.CompactPatchSmoothExtension

/-! One actual compact smooth scalar cutoff for a fixed compact support
strictly inside an open Euclidean domain. It is chosen independently of
any weak test, so every approximating test shares its compact support. -/

namespace YangMillsUniqueness.Spatial.CompactInteriorCutoff
noncomputable section
open Geometry Set Filter WeakCoulombAlignment
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000

structure Data (K U : Set Domain) where
  value : Domain → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) value
  compact_support : HasCompactSupport value
  support_subset : tsupport value⊆U
  one_on : ∀ x∈K, value x=1
  range : ∀ x, value x∈Icc 0 1

theorem nonempty_data {K U : Set Domain} (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) :
    Nonempty (Data K U) := by
  obtain ⟨W,hW,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  let χ := CompactPatchSmoothExtension.cutoff hK hW hKW
  have hs : tsupport χ⊆W := by
    intro x hx
    by_contra hn
    have hz : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := CompactPatchSmoothExtension.cutoff_zero_nhds hK hW hKW hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  refine ⟨⟨χ,CompactPatchSmoothExtension.cutoff_smooth hK hW hKW,
    hWc.of_isClosed_subset (isClosed_tsupport χ) (hs.trans subset_closure),
    hs.trans (subset_closure.trans hWU),?_,?_⟩⟩
  · exact fun x hx => CompactPatchSmoothExtension.cutoff_one hK hW hKW hx
  · exact (Classical.choose_spec (CompactPatchSmoothExtension.exists_cutoff hK hW hKW)).2.2.2

def data {K U : Set Domain} (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) : Data K U :=
  Classical.choice (nonempty_data hK hU hKU)

end
end YangMillsUniqueness.Spatial.CompactInteriorCutoff
