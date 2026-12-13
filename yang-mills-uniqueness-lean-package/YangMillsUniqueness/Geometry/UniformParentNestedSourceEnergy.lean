import YangMillsUniqueness.Geometry.UniformParentNestedCutoff
import YangMillsUniqueness.Geometry.GeometricAuxiliaryWeightedSourceIntegral

/-! Actual source coordinate energies for the exact cubic-net nested
cutoffs inherit the proved fixed uniform N0 global Y/Z comparisons. -/
namespace YangMillsUniqueness.Geometry.UniformParentNestedSourceEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

local notation "Family" => UniformParentCubicRealization.Family G c δ hδ u v
local notation "center" => UniformParentCubicRealization.center G c δ hδ u v
local notation "radius" => UniformParentCubicRealization.radius G c δ hδ u v
local notation "cutoff" => UniformParentNestedCutoff.cutoff G c δ hδ u v
local notation "value" => UniformParentNestedCutoff.value G c δ hδ u v

variable (k : Bool) (t : Icc (0 : ℝ) T)
  (Q : ∀ a : UniformParentCubicRealization.Family G c δ hδ u v,
    NodeSource ((GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV k a).node t))

def firstLocal (j : Fin 3) (a : Family) : ℝ :=
  ∫ y,RiemannianChartVolume.density (CompactBundleCover.centers a.1) y*(cutoff a j y)^2*
    firstSourceDensity (p := CompactBundleCover.centers a.1) (Q a).image y
      ∂domainMeasure (ball (center a) (radius a))
def secondLocal (j : Fin 3) (a : Family) : ℝ :=
  ∫ y,RiemannianChartVolume.density (CompactBundleCover.centers a.1) y*(cutoff a j y)^2*
    IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1) (Q a).image y
      ∂domainMeasure (ball (center a) (radius a))
local notation "E₁" => firstLocal G c δ hδ u v hT orbitU orbitV k t Q
local notation "E₂" => secondLocal G c δ hδ u v hT orbitU orbitV k t Q
local notation "Yd" => GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity G c δ hδ u v hT orbitU orbitV k t
local notation "Zd" => GeometricAuxiliaryIntrinsicScalarEnergy.secondDensity G c δ hδ u v hT orbitU orbitV k t

theorem firstLocal_eq_global (j : Fin 3) (a : Family) (ht : 0<(t : ℝ)) :
    E₁ j a=∫ x,value a j x^2*Yd ht x ∂RiemannianVolume.volume := by
  exact GeometricAuxiliaryWeightedSourceIntegral.first_coordinate_integral_eq_global G c δ hδ u v hT orbitU orbitV
    k a t (Q a) (cutoff a j) (UniformParentNestedCutoff.support_ball G c δ hδ u v a j) ht

theorem secondLocal_eq_global (j : Fin 3) (a : Family) (ht : 0<(t : ℝ)) :
    E₂ j a=∫ x,value a j x^2*Zd ht x ∂RiemannianVolume.volume := by
  exact GeometricAuxiliaryWeightedSourceIntegral.second_coordinate_integral_eq_global G c δ hδ u v hT orbitU orbitV
    k a t (Q a) (cutoff a j) (UniformParentNestedCutoff.support_ball G c δ hδ u v a j) ht

theorem first_source_bounds (ht : 0<(t : ℝ)) :
    GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht≤
      ∑ a : Family,E₁ 0 a ∧
    ∀ j : Fin 3,(∑ a : Family,E₁ j a)≤
      (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*
        GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht := by
  have h := UniformParentNestedCutoff.first_energy_bounds G c δ hδ u v hT orbitU orbitV k t ht
  have he (j : Fin 3) : (∑ a : Family,E₁ j a)=
      ∑ a : Family,∫ x,value a j x^2*Yd ht x ∂RiemannianVolume.volume :=
    Finset.sum_congr rfl (fun a _ => firstLocal_eq_global G c δ hδ u v hT orbitU orbitV k t Q j a ht)
  exact ⟨h.1.trans_eq (he 0).symm,fun j => (he j).trans_le (h.2 j)⟩

theorem second_source_bounds (ht : 0<(t : ℝ)) :
    GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht≤
      ∑ a : Family,E₂ 0 a ∧
    ∀ j : Fin 3,(∑ a : Family,E₂ j a)≤
      (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*
        GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht := by
  have h := UniformParentNestedCutoff.second_energy_bounds G c δ hδ u v hT orbitU orbitV k t ht
  have he (j : Fin 3) : (∑ a : Family,E₂ j a)=
      ∑ a : Family,∫ x,value a j x^2*Zd ht x ∂RiemannianVolume.volume :=
    Finset.sum_congr rfl (fun a _ => secondLocal_eq_global G c δ hδ u v hT orbitU orbitV k t Q j a ht)
  exact ⟨h.1.trans_eq (he 0).symm,fun j => (he j).trans_le (h.2 j)⟩

end
end YangMillsUniqueness.Geometry.UniformParentNestedSourceEnergy
