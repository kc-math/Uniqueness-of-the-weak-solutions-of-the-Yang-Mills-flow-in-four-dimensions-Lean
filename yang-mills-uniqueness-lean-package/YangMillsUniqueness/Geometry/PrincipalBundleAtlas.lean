import YangMillsUniqueness.Geometry.PrincipalCocycleBundle

/-! A principal bundle presented by actual equivariant local trivializations.
The transition functions and their cocycle are derived from those maps;
no identification with the cocycle model is assumed. -/

namespace YangMillsUniqueness.Geometry.PrincipalBundleAtlas
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [TopologicalSpace Z] (G : ClosedMatrixGroup rank) (proj : Z → M)

structure Data where
  frame : ι → Trivialization G.Point proj
  indexAt : M → ι
  covers : ∀ x, x ∈ (frame (indexAt x)).baseSet
  right : Z → G.Point → Z
  right_proj : ∀ z q, proj (right z q) = proj z
  equivariant : ∀ i z, proj z ∈ (frame i).baseSet → ∀ q,
    (frame i (right z q)).2 = (frame i z).2 * q
  smooth : ∀ i j, ContMDiffOn I 𝓘(ℝ,MatrixFiber rank) (⊤ : ℕ∞)
    (fun x => G.mat (frame j ((frame i).toOpenPartialHomeomorph.symm (x,1))).2)
    ((frame i).baseSet ∩ (frame j).baseSet)

variable (d : Data (ι := ι) G proj)

def sectionAt (i : ι) (x : M) : Z := (d.frame i).toOpenPartialHomeomorph.symm (x,1)

theorem section_proj (i : ι) {x : M} (hx : x ∈ (d.frame i).baseSet) :
    proj (sectionAt G proj d i x) = x := (d.frame i).proj_symm_apply' hx

theorem section_coordinates (i : ι) {x : M} (hx : x ∈ (d.frame i).baseSet) :
    d.frame i (sectionAt G proj d i x) = (x,1) :=
  (d.frame i).toOpenPartialHomeomorph.right_inv ((d.frame i).mem_target.mpr hx)

theorem section_right (i : ι) (z : Z) (hz : proj z ∈ (d.frame i).baseSet) :
    d.right (sectionAt G proj d i (proj z)) (d.frame i z).2 = z := by
  have hs := section_proj G proj d i hz
  apply (d.frame i).toOpenPartialHomeomorph.injOn
    ((d.frame i).mem_source.mpr (by rw [d.right_proj,hs]; exact hz))
    ((d.frame i).mem_source.mpr hz)
  apply Prod.ext
  · change (d.frame i (d.right (sectionAt G proj d i (proj z)) (d.frame i z).2)).1 = (d.frame i z).1
    rw [(d.frame i).coe_fst',d.right_proj,hs,(d.frame i).coe_fst']
    · exact hz
    · rw [d.right_proj,hs]; exact hz
  · change (d.frame i (d.right (sectionAt G proj d i (proj z)) (d.frame i z).2)).2 = (d.frame i z).2
    rw [d.equivariant i _ (by rw [hs]; exact hz),section_coordinates G proj d i hz,one_mul]

def transition (i j : ι) (x : M) : G.Point := (d.frame j (sectionAt G proj d i x)).2

theorem change_coordinates (i j : ι) (z : Z)
    (hi : proj z ∈ (d.frame i).baseSet) (hj : proj z ∈ (d.frame j).baseSet) :
    (d.frame j z).2 = transition G proj d i j (proj z) * (d.frame i z).2 := by
  have hs := section_proj G proj d i hi
  have he := d.equivariant j (sectionAt G proj d i (proj z)) (by rw [hs]; exact hj) (d.frame i z).2
  rw [section_right G proj d i z hi] at he
  exact he

def cocycle : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G where
  baseSet i := (d.frame i).baseSet
  open_baseSet i := (d.frame i).open_baseSet
  indexAt := d.indexAt
  mem_baseSet_at := d.covers
  transition := transition G proj d
  smooth := d.smooth
  cocycle i j k x hi hj hk := by
    have hs := section_proj G proj d i hi
    have he := change_coordinates G proj d j k (sectionAt G proj d i x)
      (by rw [hs]; exact hj) (by rw [hs]; exact hk)
    simpa only [hs,transition] using he

include d in
theorem continuous_proj : Continuous proj := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (d.frame (d.indexAt (proj z))).continuousAt_proj
    ((d.frame (d.indexAt (proj z))).mem_source.mpr (d.covers (proj z)))

end
end YangMillsUniqueness.Geometry.PrincipalBundleAtlas
