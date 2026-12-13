import YangMillsUniqueness.Geometry.ClosedGroupPoints
import YangMillsUniqueness.Geometry.ManifoldTangentMetric

/-! Smooth matrix-group cocycles on an actual open manifold cover.
These are geometric gluing data, independent of any previously assumed
vector bundle or reference connection. -/

namespace YangMillsUniqueness.Geometry.SmoothPrincipalCocycle
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {ι : Type*} (G : ClosedMatrixGroup rank)

structure Data where
  baseSet : ι → Set M
  open_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : M → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  transition : ι → ι → M → G.Point
  smooth : ∀ i j, ContMDiffOn I 𝓘(ℝ,MatrixFiber rank) (⊤ : ℕ∞)
    (fun x => G.mat (transition i j x)) (baseSet i ∩ baseSet j)
  cocycle : ∀ i j k x, x ∈ baseSet i → x ∈ baseSet j → x ∈ baseSet k →
    transition i k x = transition j k x * transition i j x

def trivial (i₀ : ι) : Data (M := M) (ι := ι) G where
  baseSet _ := univ
  open_baseSet _ := isOpen_univ
  indexAt _ := i₀
  mem_baseSet_at _ := mem_univ _
  transition _ _ _ := 1
  smooth _ _ := contMDiff_const.contMDiffOn
  cocycle _ _ _ _ _ _ _ := (one_mul (1 : G.Point)).symm

variable (c : Data (M := M) (ι := ι) G)

theorem transition_self (i : ι) {x : M} (hx : x ∈ c.baseSet i) : c.transition i i x = 1 := by
  have he : c.transition i i x * 1 = c.transition i i x * c.transition i i x := by
    rw [mul_one]
    exact c.cocycle i i i x hx hx hx
  exact (mul_left_cancel he).symm

theorem transition_inverse (i j : ι) {x : M} (hx : x ∈ c.baseSet i ∩ c.baseSet j) :
    c.transition j i x = (c.transition i j x)⁻¹ := by
  apply mul_right_cancel (b := c.transition i j x)
  rw [inv_mul_cancel,← c.cocycle i j i x hx.1 hx.2 hx.1,transition_self G c i hx.1]

theorem covers (x : M) : ∃ i, x ∈ c.baseSet i := ⟨c.indexAt x,c.mem_baseSet_at x⟩

theorem continuous_transition (i j : ι) : ContinuousOn (c.transition i j) (c.baseSet i ∩ c.baseSet j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_induced_rng.mpr
  exact (c.smooth i j).continuousOn.domRestrict

end
end YangMillsUniqueness.Geometry.SmoothPrincipalCocycle
