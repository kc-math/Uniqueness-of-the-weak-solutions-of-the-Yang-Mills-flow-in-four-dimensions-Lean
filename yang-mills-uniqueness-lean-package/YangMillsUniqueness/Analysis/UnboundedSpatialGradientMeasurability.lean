import YangMillsUniqueness.Analysis.SpatialGradientMeasurability

/-! Pointwise spatial weak gradients form a genuine strongly measurable
field without a uniform gradient bound. The closed Sobolev graph has an
injective value projection, and Lusin--Souslin makes its inverse on the
range measurable. Weak-gradient uniqueness identifies any pointwise lift
with that measurable one. No time integrability is inferred from this. -/

namespace YangMillsUniqueness.UnboundedSpatialGradientMeasurability
noncomputable section
open MeasureTheory Geometry Set Filter WithLp
open Spatial Spatial.WeakCoulombAlignment Spatial.WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
variable {rank : ℕ} {ι : Type*} [MeasurableSpace ι]
  {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem exists_gradient (hU : IsOpen U)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)) (hq : StronglyMeasurable q)
    (hgrad : ∀ t,∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),WeakGradient U (q t) D) :
    ∃ D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U),
      StronglyMeasurable D ∧ ∀ t,WeakGradient U (q t) (D t) := by
  borelize ↥(Lp (MatrixFiber rank) 2 (domainMeasure U))
  borelize ↥(Lp (CoefficientFiber rank) 2 (domainMeasure U))
  borelize (Ambient (rank := rank) U)
  letI : SecondCountableTopology (Lp (MatrixFiber rank) 2 (domainMeasure U)) := inferInstance
  letI : SecondCountableTopology (Lp (CoefficientFiber rank) 2 (domainMeasure U)) := inferInstance
  letI : CompleteSpace (Ambient (rank := rank) U) := inferInstance
  letI : SecondCountableTopology (Ambient (rank := rank) U) := inferInstance
  letI : PolishSpace (Ambient (rank := rank) U) := inferInstance
  letI : PolishSpace (weakGraph (rank := rank) U) := (weakGraph_isClosed U).polishSpace
  let P : weakGraph (rank := rank) U →L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure U) :=
    (valueProjection U).comp (weakGraph U).subtypeL
  have hPinj : Function.Injective P := by
    intro z w he
    have hz := (mem_weakGraph_iff U z.val).mp z.property
    have hw := (mem_weakGraph_iff U w.val).mp w.property
    have hval : z.val.fst=w.val.fst := he
    have hder : z.val.snd=w.val.snd := LocalWeakGradientUniqueness.weakGradient_unique hU z.val.fst
      z.val.snd w.val.snd hz (hval.symm ▸ hw)
    apply Subtype.ext
    exact (WithLp.equiv 2 _).injective (Prod.ext hval hder)
  have hP : MeasurableEmbedding P := P.continuous.measurableEmbedding hPinj
  choose D hD using hgrad
  let g : ι → weakGraph (rank := rank) U := fun t => ⟨toLp 2 (q t,D t),(mem_weakGraph_iff U _).mpr (hD t)⟩
  have hg : Measurable g := hP.measurable_comp_iff.mp (by change Measurable q; exact hq.measurable)
  let L : weakGraph (rank := rank) U →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
    (gradientProjection U).comp (weakGraph U).subtypeL
  have hm : Measurable D := L.continuous.measurable.comp hg
  exact ⟨D,hm.stronglyMeasurable,hD⟩

theorem stronglyMeasurable_gradient (hU : IsOpen U)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)) (hq : StronglyMeasurable q)
    (D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : ∀ t,WeakGradient U (q t) (D t)) :
    StronglyMeasurable D := by
  obtain ⟨E,hm,hE⟩ := exists_gradient hU q hq (fun t => ⟨D t,hw t⟩)
  have he : E=D := funext fun t => LocalWeakGradientUniqueness.weakGradient_unique hU _ _ _ (hE t) (hw t)
  rwa [he] at hm

theorem exists_gradient_with_bound (hU : IsOpen U)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)) (hq : StronglyMeasurable q) (M : ι → ℝ)
    (hgrad : ∀ t,∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U (q t) D ∧ ‖D‖≤M t) :
    ∃ D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U),
      StronglyMeasurable D ∧ (∀ t,WeakGradient U (q t) (D t)) ∧ ∀ t,‖D t‖≤M t := by
  obtain ⟨E,hm,hE⟩ := exists_gradient hU q hq (fun t => (hgrad t).imp (fun _ h => h.1))
  refine ⟨E,hm,hE,fun t => ?_⟩
  obtain ⟨D,hw,hb⟩ := hgrad t
  rwa [LocalWeakGradientUniqueness.weakGradient_unique hU _ _ _ (hE t) hw]

end
end YangMillsUniqueness.UnboundedSpatialGradientMeasurability
