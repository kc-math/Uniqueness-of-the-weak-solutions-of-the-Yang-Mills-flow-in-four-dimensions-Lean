import YangMillsUniqueness.Geometry.ChartMetricEnergy
import YangMillsUniqueness.Analysis.UniformLocalCurvaturePaths
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform small curvature covers contained in an actual coordinate domain

Compactness in the genuine density-weighted L2 space supplies smallness
uniformly over the entire family. The radius is capped using a proved
compact-inside-open neighborhood, so every doubled ball stays inside
the chart. No local energy bound or finite cover is assumed.
-/

namespace YangMillsUniqueness.Geometry.ChartMetricCover
noncomputable section
open MeasureTheory Set Filter Metric Spatial.WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V]

theorem density_compact_interior_cover {j : Domain → ℝ} (hj : Continuous j)
    {U L : Set Domain} (hU : IsOpen U) (hL : IsCompact L) (hLU : L⊆U)
    {Q : Set (Lp V 2 (ChartMetricDensity.measure j U))} (hQ : IsCompact Q)
    {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∃ centers : Finset Domain,
      (∀ x∈centers,x∈L) ∧ L⊆⋃x∈centers,ball x r ∧
      (∀ x∈centers,ball x (2*r)⊆U) ∧
      ∀ x∈centers,∀q∈Q,‖UniformLocalCurvature.restriction q (ball x (2*r))‖<ε := by
  classical
  letI := ChartMetricEnergy.density_noAtoms j U
  letI := ChartMetricEnergy.density_outerRegular hj U
  obtain ⟨R0,hR0,hbound⟩ := UniformLocalCurvature.compact_uniform_small_balls hQ hL hε
  obtain ⟨δ,hδ,hinside⟩ := hL.exists_thickening_subset_open hU hLU
  let R : ℝ := min R0 δ
  have hR : 0<R := lt_min hR0 hδ
  have hcover : L⊆⋃x : L,ball x.1 (R/2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by positivity)⟩
  obtain ⟨s,hs⟩ := hL.elim_finite_subcover (fun x : L => ball x.1 (R/2)) (fun _ => isOpen_ball) hcover
  refine ⟨R/2,by positivity,s.image Subtype.val,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  · intro x hx
    obtain ⟨y,hys,hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨y.1,Finset.mem_image.mpr ⟨y,hys,rfl⟩,hxy⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    have he : 2*(R/2)=R := by ring
    rw [he]
    exact (ball_subset_ball (min_le_right R0 δ)).trans ((ball_subset_thickening y.2 δ).trans hinside)
  · intro x hx q hq
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    apply UniformLocalCurvature.norm_restriction_lt hε
    have he : 2*(R/2)=R := by ring
    rw [he]
    exact (eLpNorm_mono_measure q (Measure.restrict_mono_set _ (ball_subset_ball (min_le_left R0 δ)))).trans_lt
      (hbound y.1 y.2 q hq)

theorem gram_two_paths_interior_cover {g : ChartMetricGram.GramField} (hg : Continuous g)
    {U L : Set Domain} (hU : IsOpen U) (hL : IsCompact L) (hLU : L⊆U)
    {P : Type*} [TopologicalSpace P] {T : Set P} (hT : IsCompact T)
    {F H : P → Lp V 2 (ChartMetricGram.volume g U)} (hF : ContinuousOn F T) (hH : ContinuousOn H T)
    {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∃ centers : Finset Domain,
      (∀ x∈centers,x∈L) ∧ L⊆⋃x∈centers,ball x r ∧
      (∀ x∈centers,ball x (2*r)⊆U) ∧
      ∀ x∈centers,∀t∈T,
        ‖UniformLocalCurvature.restriction (F t) (ball x (2*r))‖<ε ∧
        ‖UniformLocalCurvature.restriction (H t) (ball x (2*r))‖<ε := by
  have hQ := (hT.image_of_continuousOn hF).union (hT.image_of_continuousOn hH)
  obtain ⟨r,hr,s,hs,hcover,hinside,hbound⟩ :=
    density_compact_interior_cover (ChartMetricGram.continuous_density hg) hU hL hLU hQ hε
  refine ⟨r,hr,s,hs,hcover,hinside,fun x hx t ht => ?_⟩
  exact ⟨hbound x hx (F t) (Or.inl ⟨t,ht,rfl⟩),hbound x hx (H t) (Or.inr ⟨t,ht,rfl⟩)⟩

end
end YangMillsUniqueness.Geometry.ChartMetricCover
