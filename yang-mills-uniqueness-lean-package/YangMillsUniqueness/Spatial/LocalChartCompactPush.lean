import YangMillsUniqueness.Spatial.NonlinearChartDifferential
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! A genuine compact smooth test pushed through a local chart.
Multiplication by a locally smooth coefficient is allowed. The actual
compact image controls support and proves smoothness of the zero
extension across the boundary of the chart target. -/

namespace YangMillsUniqueness.Spatial.LocalChartCompactPush
noncomputable section
open Set Filter Geometry WeakCoulombAlignment
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : OpenPartialHomeomorph Domain Domain) (φ : Domain → ℝ) (f : Domain → V)

def push (x : Domain) : V := by
  classical
  exact e.target.indicator (fun z => φ (e.symm z) • f z) x

theorem push_of_mem {x : Domain} (hx : x∈e.target) : push e φ f x=φ (e.symm x) • f x :=
  indicator_of_mem hx _

theorem push_of_notMem {x : Domain} (hx : x∉e.target) : push e φ f x=0 :=
  indicator_of_notMem hx _

theorem support_subset : Function.support (push e φ f)⊆e '' tsupport φ := by
  intro x hx
  have ht : x∈e.target := by
    by_contra hn
    exact hx (push_of_notMem e φ f hn)
  have hφ : φ (e.symm x)≠0 := by
    intro hz
    exact hx (by rw [push_of_mem e φ f ht,hz,zero_smul])
  exact ⟨e.symm x,subset_tsupport φ hφ,e.right_inv ht⟩

theorem image_compact (hφ : HasCompactSupport φ) (hs : tsupport φ⊆e.source) :
    IsCompact (e '' tsupport φ) :=
  hφ.image_of_continuousOn (e.continuousOn.mono hs)

theorem tsupport_subset (hφ : HasCompactSupport φ) (hs : tsupport φ⊆e.source) :
    tsupport (push e φ f)⊆e '' tsupport φ :=
  closure_minimal (support_subset e φ f) (image_compact e φ hφ hs).isClosed

theorem compact_support (hφ : HasCompactSupport φ) (hs : tsupport φ⊆e.source) :
    HasCompactSupport (push e φ f) :=
  (image_compact e φ hφ hs).of_isClosed_subset (isClosed_tsupport _) (tsupport_subset e φ f hφ hs)

theorem smooth (hi : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆e.source)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f e.target) : ContDiff ℝ (⊤ : ℕ∞) (push e φ f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x∈e.target
  · have hlocal := (hφ.contDiffAt.comp x (hi.contDiffAt (e.open_target.mem_nhds hx))).smul
      (hf.contDiffAt (e.open_target.mem_nhds hx))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact push_of_mem e φ f hy
  · have hn : x∉tsupport (push e φ f) := by
      intro ht
      obtain ⟨y,hy,rfl⟩ := tsupport_subset e φ f hc hs ht
      exact hx (e.map_source (hs hy))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

theorem at_image {y : Domain} (hy : y∈e.source) : push e φ f (e y)=φ y • f (e y) := by
  rw [push_of_mem e φ f (e.map_source hy),e.left_inv hy]

theorem mem_submodule (L : Submodule ℝ V) (hf : ∀ x∈e.target,f x∈L) (x : Domain) :
    push e φ f x∈L := by
  by_cases hx : x∈e.target
  · rw [push_of_mem e φ f hx]
    exact L.smul_mem _ (hf x hx)
  · rw [push_of_notMem e φ f hx]
    exact L.zero_mem

end
end YangMillsUniqueness.Spatial.LocalChartCompactPush
