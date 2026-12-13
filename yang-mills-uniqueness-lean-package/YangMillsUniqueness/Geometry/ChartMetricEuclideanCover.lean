import YangMillsUniqueness.Geometry.ChartMetricCover
import YangMillsUniqueness.Gauge.UniformSmoothCoulombBall

/-!
# Actual Euclidean small-curvature thresholds for weighted chart paths

The inverse of the constructed chart L2 equivalence transports compact
families continuously to Euclidean classes. A genuine interior cover
then makes their local Euclidean norms small. Each local class lives on
the literal Lebesgue ball measure, so the static rank-only threshold
has precisely its existing meaning. No metric tensor norm is identified.
-/

namespace YangMillsUniqueness.Geometry.ChartMetricEuclideanCover
noncomputable section
open MeasureTheory Set Filter Metric Spatial.WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V]

def ballClass {U : Set Domain} (q : Lp V 2 (domainMeasure U))
    (x : Domain) (r : ℝ) (hball : ball x r⊆U) : Lp V 2 (domainMeasure (ball x r)) :=
  ((Lp.memLp q).mono_measure (Measure.restrict_mono_set _ hball)).toLp q

theorem ballClass_ae {U : Set Domain} (q : Lp V 2 (domainMeasure U))
    (x : Domain) (r : ℝ) (hball : ball x r⊆U) :
    ballClass q x r hball =ᵐ[domainMeasure (ball x r)] q :=
  ((Lp.memLp q).mono_measure (Measure.restrict_mono_set _ hball)).coeFn_toLp

theorem norm_ballClass {U : Set Domain} (q : Lp V 2 (domainMeasure U))
    (x : Domain) (r : ℝ) (hball : ball x r⊆U) :
    ‖ballClass q x r hball‖=‖UniformLocalCurvature.restriction q (ball x r)‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (ballClass_ae q x r hball),
    eLpNorm_congr_ae (UniformLocalCurvature.restriction_ae q (ball x r))]
  congr 1
  change eLpNorm q 2 ((volume : Measure Domain).restrict (ball x r))=
    eLpNorm q 2 (((volume : Measure Domain).restrict U).restrict (ball x r))
  rw [Measure.restrict_restrict measurableSet_ball,inter_eq_left.mpr hball]

theorem euclidean_compact_interior_cover {U L : Set Domain}
    (hU : IsOpen U) (hL : IsCompact L) (hLU : L⊆U)
    {Q : Set (Lp V 2 (domainMeasure U))} (hQ : IsCompact Q) {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∃ centers : Finset Domain,
      (∀ x∈centers,x∈L) ∧ L⊆⋃x∈centers,ball x r ∧
      ∃ hinside : ∀ x∈centers,ball x (2*r)⊆U,
        ∀ x (hx : x∈centers),∀q∈Q,‖ballClass q x (2*r) (hinside x hx)‖<ε := by
  have hh := @ChartMetricCover.density_compact_interior_cover V _ (fun _ : Domain => (1 : ℝ))
    continuous_const U L hU hL hLU
  have hμ : ChartMetricDensity.measure (fun _ : Domain => (1 : ℝ)) U=domainMeasure U := by
    rw [ChartMetricDensity.measure,withDensity_const,ENNReal.ofReal_one,one_smul]
  rw [hμ] at hh
  obtain ⟨r,hr,s,hs,hcover,hinside,hbound⟩ := hh hQ hε
  refine ⟨r,hr,s,hs,hcover,hinside,?_⟩
  intro x hx q hq
  rw [norm_ballClass]
  exact hbound x hx q hq

variable [NormedSpace ℝ V]
variable {g : ChartMetricGram.GramField} {K U L : Set Domain}
variable (hK : IsCompact K) (hne : K.Nonempty) (hg : Continuous g)
variable (hpos : ∀x∈K,(g x).PosDef) (hU : IsOpen U) (hUK : U⊆K)
variable (hL : IsCompact L) (hLU : L⊆U)

include hL hLU in
theorem gram_two_paths_euclidean_cover {P : Type*} [TopologicalSpace P] {T : Set P} (hT : IsCompact T)
    {F H : P → Lp V 2 (ChartMetricGram.volume g U)} (hF : ContinuousOn F T) (hH : ContinuousOn H T)
    {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∃ centers : Finset Domain,
      (∀x∈centers,x∈L) ∧ L⊆⋃x∈centers,ball x r ∧
      ∃ hinside : ∀x∈centers,ball x (2*r)⊆U,
        ∀x (hx : x∈centers),∀t∈T,
          ‖ballClass ((ChartMetricGram.equivalence hK hne hg hpos hU.measurableSet hUK).symm (F t))
            x (2*r) (hinside x hx)‖<ε ∧
          ‖ballClass ((ChartMetricGram.equivalence hK hne hg hpos hU.measurableSet hUK).symm (H t))
            x (2*r) (hinside x hx)‖<ε := by
  let E := ChartMetricGram.equivalence (V := V) hK hne hg hpos hU.measurableSet hUK
  have hFe : ContinuousOn (fun t => E.symm (F t)) T := E.symm.continuous.comp_continuousOn hF
  have hHe : ContinuousOn (fun t => E.symm (H t)) T := E.symm.continuous.comp_continuousOn hH
  have hQ := (hT.image_of_continuousOn hFe).union (hT.image_of_continuousOn hHe)
  obtain ⟨r,hr,s,hs,hcover,hinside,hbound⟩ := euclidean_compact_interior_cover hU hL hLU hQ hε
  refine ⟨r,hr,s,hs,hcover,hinside,fun x hx t ht => ?_⟩
  exact ⟨hbound x hx (E.symm (F t)) (Or.inl ⟨t,ht,rfl⟩),
    hbound x hx (E.symm (H t)) (Or.inr ⟨t,ht,rfl⟩)⟩

variable {rank : ℕ}

include hL hLU in
theorem curvature_static_threshold_cover {P : Type*} [TopologicalSpace P] {T : Set P} (hT : IsCompact T)
    {F H : P → Lp (HilbertCurvature.TensorFiber rank) 2 (ChartMetricGram.volume g U)}
    (hF : ContinuousOn F T) (hH : ContinuousOn H T) :
    ∃ r : ℝ, 0<r ∧ ∃ centers : Finset Domain,
      (∀x∈centers,x∈L) ∧ L⊆⋃x∈centers,ball x r ∧
      ∃ hinside : ∀x∈centers,ball x (2*r)⊆U,
        ∀x (hx : x∈centers),∀t∈T,
          ‖ballClass ((ChartMetricGram.equivalence hK hne hg hpos hU.measurableSet hUK).symm (F t))
            x (2*r) (hinside x hx)‖<Gauge.UniformSmoothCoulombBall.epsilon rank ∧
          ‖ballClass ((ChartMetricGram.equivalence hK hne hg hpos hU.measurableSet hUK).symm (H t))
            x (2*r) (hinside x hx)‖<Gauge.UniformSmoothCoulombBall.epsilon rank :=
  gram_two_paths_euclidean_cover hK hne hg hpos hU hUK hL hLU hT hF hH
    (Gauge.UniformSmoothCoulombBall.epsilon_pos rank)

end
end YangMillsUniqueness.Geometry.ChartMetricEuclideanCover
