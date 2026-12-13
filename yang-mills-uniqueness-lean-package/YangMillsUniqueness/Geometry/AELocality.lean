import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Compactness.Lindelof

/-! AE predicates are local on a second-countable space. The proof
selects a countable open subcover before combining exceptional sets.
There is no measurability assumption on the predicate itself. -/

namespace YangMillsUniqueness.Geometry.AELocality
open MeasureTheory Set
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]

theorem of_open_neighborhoods (μ : Measure X) {V : Set X} {P : X → Prop}
    (h : ∀ x ∈ V, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ᵐ y ∂μ.restrict W, P y) :
    ∀ᵐ x ∂μ.restrict V, P x := by
  let C := {W : Set X // IsOpen W ∧ ∀ᵐ y ∂μ.restrict W, P y}
  have hc : V ⊆ ⋃ W : C, W.val := by
    intro x hx
    obtain ⟨W, ho, hw, hp⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨W, ho, hp⟩, hw⟩
  obtain ⟨c, hcount, hcover⟩ := (HereditarilyLindelofSpace.isLindelof V).elim_countable_subcover
    (fun W : C => W.val) (fun W => W.property.1) hc
  exact ae_restrict_of_ae_restrict_of_subset hcover
    ((ae_restrict_biUnion_iff (fun W : C => W.val) hcount P).mpr (fun W _ => W.property.2))

end YangMillsUniqueness.Geometry.AELocality
