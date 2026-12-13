import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.Restrict

/-! Almost-everywhere local facts glue over open neighborhoods in a
second-countable space. A countable subcover is constructed before the
null sets are combined; no uncountable intersection of full-measure sets
is used. -/

namespace YangMillsUniqueness.Spatial.OpenDomainAE
open MeasureTheory Set Filter

theorem of_open_neighborhoods {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) {U : Set X} {P : X → Prop}
    (h : ∀ x ∈ U, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ᵐ y ∂μ.restrict W, P y) :
    ∀ᵐ x ∂μ.restrict U, P x := by
  choose W ho hx hp using fun x : U => h x.val x.property
  have hcover : U ⊆ ⋃ x : U, W x := fun x hxU => mem_iUnion.mpr ⟨⟨x,hxU⟩,hx ⟨x,hxU⟩⟩
  obtain ⟨K,hK,hKU⟩ := (show IsLindelof U from IsLindelof.of_coe).elim_countable_subcover W ho hcover
  have hall : ∀ᵐ x ∂μ.restrict (⋃ i ∈ K, W i), P x :=
    (ae_restrict_biUnion_iff W hK P).mpr (fun i _ => hp i)
  exact hall.filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl))

end YangMillsUniqueness.Spatial.OpenDomainAE
