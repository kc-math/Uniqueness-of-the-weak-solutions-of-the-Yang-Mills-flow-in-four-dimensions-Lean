import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! A measure is constructed from countably many compatible local
measures. Disjointification prevents double counting. Restriction to
each original chart recovers its actual local measure, and this property
determines the global measure uniquely. -/

namespace YangMillsUniqueness.Geometry.GluedLocalMeasure
noncomputable section
open MeasureTheory Set
variable {X : Type*} [MeasurableSpace X]
  (U : ℕ → Set X) (μ : ℕ → Measure X)

def glued : Measure X := Measure.sum (fun i => (μ i).restrict (disjointed U i))

theorem restrict_eq (hU : ∀ i, MeasurableSet (U i)) (hcover : (⋃ i, U i) = univ)
    (hcompat : ∀ i j, (μ i).restrict (U j) = (μ j).restrict (U i)) (i : ℕ) :
    (glued U μ).restrict (U i) = μ i := by
  rw [glued, Measure.restrict_sum _ (hU i)]
  have he (j : ℕ) : ((μ j).restrict (disjointed U j)).restrict (U i) = (μ i).restrict (disjointed U j) := by
    rw [Measure.restrict_comm (hU i), hcompat j i,
      Measure.restrict_restrict_of_subset (disjointed_subset U j)]
  simp_rw [he]
  rw [← Measure.restrict_iUnion (disjoint_disjointed U) (MeasurableSet.disjointed hU),
    iUnion_disjointed, hcover, Measure.restrict_univ]

theorem unique (hU : ∀ i, MeasurableSet (U i)) (hcover : (⋃ i, U i) = univ)
    (hcompat : ∀ i j, (μ i).restrict (U j) = (μ j).restrict (U i))
    (ν : Measure X) (hν : ∀ i, ν.restrict (U i) = μ i) : ν = glued U μ := by
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro i
  rw [hν i, restrict_eq U μ hU hcover hcompat i]

end
end YangMillsUniqueness.Geometry.GluedLocalMeasure
