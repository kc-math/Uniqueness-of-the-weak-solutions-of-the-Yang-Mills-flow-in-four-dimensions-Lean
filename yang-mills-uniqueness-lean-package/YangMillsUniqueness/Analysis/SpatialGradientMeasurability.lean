import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Strong measurability of the spatial gradient

On an open finite-volume Euclidean domain, the actual closed weak Sobolev
graph has an injective value projection, by uniqueness of distributional
gradients. The graph is Polish: its two L2 factors are separable and it is
closed. Lusin--Souslin therefore makes the value projection a measurable
embedding. Any pointwise graph lift of a strongly measurable value field
is then measurable, and its gradient is strongly measurable in the
separable coefficient L2 space.

This constructs a genuine Bochner measurable spatial gradient from
pointwise weak-gradient existence, without a measurable-selection
hypothesis. A uniform spatial gradient bound yields an actual L-infinity
time class for any measure on the parameter space. No spatial equation
beyond the displayed weak derivative identity is asserted.
-/

namespace YangMillsUniqueness.SpatialGradientMeasurability

noncomputable section
open MeasureTheory Geometry Set Filter WithLp
open Spatial Spatial.WeakCoulombAlignment Spatial.WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

variable {rank : ℕ} {ι : Type*} [MeasurableSpace ι]
  {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

/-- Pointwise bounded weak gradients of a strongly measurable L2 field
form an actual strongly measurable L2-valued map, with every pointwise
weak identity and the same uniform bound. -/
theorem exists_stronglyMeasurable_gradient (hU : IsOpen U)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : StronglyMeasurable q) {M : ℝ}
    (hgrad : ∀ t, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U (q t) D ∧ ‖D‖ ≤ M) :
    ∃ D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U),
      StronglyMeasurable D ∧ (∀ t, WeakGradient U (q t) (D t)) ∧
        (∀ t, ‖D t‖ ≤ M) := by
  borelize ↥(Lp (MatrixFiber rank) 2 (domainMeasure U))
  borelize ↥(Lp (CoefficientFiber rank) 2 (domainMeasure U))
  borelize (Ambient (rank := rank) U)
  letI : SecondCountableTopology (Lp (MatrixFiber rank) 2 (domainMeasure U)) := inferInstance
  letI : SecondCountableTopology (Lp (CoefficientFiber rank) 2 (domainMeasure U)) := inferInstance
  letI : CompleteSpace (Ambient (rank := rank) U) := inferInstance
  letI : SecondCountableTopology (Ambient (rank := rank) U) := inferInstance
  letI : PolishSpace (Ambient (rank := rank) U) := inferInstance
  letI : PolishSpace (weakGraph (rank := rank) U) := (weakGraph_isClosed U).polishSpace
  let P : weakGraph (rank := rank) U →L[ℝ]
      Lp (MatrixFiber rank) 2 (domainMeasure U) :=
    (valueProjection U).comp (weakGraph U).subtypeL
  have hPinj : Function.Injective P := by
    intro z w he
    have hz := (mem_weakGraph_iff U z.val).mp z.property
    have hw := (mem_weakGraph_iff U w.val).mp w.property
    have hval : z.val.fst = w.val.fst := he
    have hder : z.val.snd = w.val.snd :=
      Spatial.LocalWeakGradientUniqueness.weakGradient_unique hU z.val.fst
        z.val.snd w.val.snd hz (hval.symm ▸ hw)
    apply Subtype.ext
    exact (WithLp.equiv 2 _).injective (Prod.ext hval hder)
  have hP : MeasurableEmbedding P := P.continuous.measurableEmbedding hPinj
  choose D hD hbound using hgrad
  let g : ι → weakGraph (rank := rank) U := fun t =>
    ⟨toLp 2 (q t, D t), (mem_weakGraph_iff U _).mpr (hD t)⟩
  have hg : Measurable g := hP.measurable_comp_iff.mp (by
    change Measurable q
    exact hq.measurable)
  let L : weakGraph (rank := rank) U →L[ℝ]
      Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
    (gradientProjection U).comp (weakGraph U).subtypeL
  have hDmeas : Measurable D := L.continuous.measurable.comp hg
  exact ⟨D, hDmeas.stronglyMeasurable, hD, hbound⟩

/-- The constructed spatial gradient has actual Bochner L-infinity
membership for any time measure, in addition to the all-time identities. -/
theorem exists_stronglyMeasurable_gradient_memLp_top (ν : Measure ι) (hU : IsOpen U)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hq : StronglyMeasurable q) {M : ℝ}
    (hgrad : ∀ t, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U (q t) D ∧ ‖D‖ ≤ M) :
    ∃ D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U),
      StronglyMeasurable D ∧ (∀ t, WeakGradient U (q t) (D t)) ∧
        (∀ t, ‖D t‖ ≤ M) ∧ MemLp D ∞ ν := by
  obtain ⟨D, hm, hD, hb⟩ := exists_stronglyMeasurable_gradient hU q hq hgrad
  exact ⟨D, hm, hD, hb, memLp_top_of_bound hm.aestronglyMeasurable M
    (Eventually.of_forall hb)⟩

end
end YangMillsUniqueness.SpatialGradientMeasurability
