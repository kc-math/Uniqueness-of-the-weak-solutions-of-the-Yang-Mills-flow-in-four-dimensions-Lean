import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Complete Hilbert spaces of compatible finite-atlas data

Compatibility is the kernel of the difference of actual continuous
overlap maps. All overlap constraints are imposed, including an infinite
family when needed. Completeness follows from the closed graph, not an
assumption that local data can already be glued to a global section.
-/

namespace YangMillsUniqueness.Geometry.CompatibleHilbertAtlas
noncomputable section
open Set
open scoped Topology
variable {ι κ : Type*} [Fintype ι] (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℝ (H i)]
  (K : κ → Type*) [∀ k, NormedAddCommGroup (K k)] [∀ k, NormedSpace ℝ (K k)]
  (left right : κ → ι) (L : ∀ k, H (left k) →L[ℝ] K k) (R : ∀ k, H (right k) →L[ℝ] K k)

abbrev Ambient := PiLp 2 H
def constraint (k : κ) : Ambient H →L[ℝ] K k :=
  (L k).comp (PiLp.proj 2 (𝕜 := ℝ) H (left k)) - (R k).comp (PiLp.proj 2 (𝕜 := ℝ) H (right k))
def compatible : Submodule ℝ (Ambient H) := ⨅ k : κ, LinearMap.ker (constraint H K left right L R k).toLinearMap

omit [Fintype ι] in
theorem mem_compatible_iff (z : Ambient H) : z ∈ compatible H K left right L R ↔ ∀ k, L k (z (left k)) = R k (z (right k)) := by
  simp only [compatible, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ k, L k (z (left k)) - R k (z (right k)) = 0) ↔ _
  simp only [sub_eq_zero]

omit [Fintype ι] in
theorem compatible_isClosed : IsClosed (compatible H K left right L R : Set (Ambient H)) := by
  simp only [compatible, Submodule.coe_iInf]
  exact isClosed_iInter fun k => ContinuousLinearMap.isClosed_ker (constraint H K left right L R k)

abbrev Space := compatible H K left right L R
instance completeSpace [∀ i, CompleteSpace (H i)] : CompleteSpace (Space H K left right L R) :=
  (compatible_isClosed H K left right L R).completeSpace_coe

def localValue (i : ι) : Space H K left right L R →L[ℝ] H i :=
  (PiLp.proj 2 (𝕜 := ℝ) H i).comp (compatible H K left right L R).subtypeL

omit [Fintype ι] in
theorem overlap (z : Space H K left right L R) (k : κ) :
    L k (localValue H K left right L R (left k) z) = R k (localValue H K left right L R (right k) z) :=
  (mem_compatible_iff H K left right L R z.val).mp z.property k

theorem norm_sq (z : Space H K left right L R) :
    ‖z‖ ^ 2 = ∑ i, ‖localValue H K left right L R i z‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ z.val

end
end YangMillsUniqueness.Geometry.CompatibleHilbertAtlas
