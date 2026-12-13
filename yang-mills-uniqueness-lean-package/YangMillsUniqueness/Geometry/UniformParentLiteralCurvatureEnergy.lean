import YangMillsUniqueness.Geometry.UniformParentJointSourceRealization
import YangMillsUniqueness.Geometry.MetricCurvatureSecondNormComparison

/-! The literal intrinsic M/N energies of the SAME proper orbit images,
with the exact existing nested cover comparisons and fixed N0. -/
namespace YangMillsUniqueness.Geometry.UniformParentLiteralCurvatureEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicNodeSourceIndependence MetricCurvatureSecondNormComparison
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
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
local notation "inside" => UniformParentCubicRealization.inside G c δ hδ u v
local notation "cutoff" => UniformParentNestedCutoff.cutoff G c δ hδ u v
local notation "orbit" => GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV

def firstLocal (k : Bool) (a : Family) (j : Fin 3) (t : ℝ) : ℝ :=
  ∫ x,(cutoff a j x)^2*firstDensity (CompactBundleCover.centers a.1) ((orbit k a.1).image t) x
    ∂domainMeasure (ball (center a) (radius a))

def secondLocal (k : Bool) (a : Family) (j : Fin 3) (t : ℝ) : ℝ :=
  ∫ x,(cutoff a j x)^2*secondDensity (CompactBundleCover.centers a.1) ((orbit k a.1).image t) x
    ∂domainMeasure (ball (center a) (radius a))

theorem local_nonneg (k : Bool) (a : Family) (j : Fin 3) (t : ℝ) :
    0≤firstLocal G c δ hδ u v orbitU orbitV k a j t ∧
      0≤secondLocal G c δ hδ u v orbitU orbitV k a j t := by
  have hp (x : Domain) (hx : x∈ball (center a) (radius a)) :=
    GeometricAuxiliaryIntrinsicScalarEnergy.source_density_nonneg (CompactBundleCover.centers a.1)
      ((orbit k a.1).image t) ((CompactBundleCover.patches a.1).patch_target ((inside a) hx))
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact mul_nonneg (sq_nonneg _) (mul_nonneg
      (RiemannianChartVolume.density_nonneg (CompactBundleCover.centers a.1) x) (hp x hx).1)
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact mul_nonneg (sq_nonneg _) (mul_nonneg
      (RiemannianChartVolume.density_nonneg (CompactBundleCover.centers a.1) x) (hp x hx).2)

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem source_first_eq (k : Bool) (a : Family) (t : Icc (0 : ℝ) T)
    (ht : (t : ℝ)∈Ioo 0 T) (j : Fin 3) :
    UniformParentNestedSourceEnergy.firstLocal G c δ hδ u v hT orbitU orbitV k t
      (fun a' => UniformParentJointSourceRealization.source G c δ hδ u v hT orbitU orbitV k a' hJoint t ht) j a=
        firstLocal G c δ hδ u v orbitU orbitV k a j t := by
  apply (UniformParentJointSourceRealization.firstLocal_eq_image
    G c δ hδ u v hT orbitU orbitV k a hJoint t ht j).trans
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    change RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*(cutoff a j x)^2*
      firstSourceDensity (p := CompactBundleCover.centers a.1) ((orbit k a.1).image t) x=
        (cutoff a j x)^2*(RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*
          firstSourceDensity (p := CompactBundleCover.centers a.1) ((orbit k a.1).image t) x)
    ring)

include hJoint in
theorem source_second_eq (k : Bool) (a : Family) (t : Icc (0 : ℝ) T)
    (ht : (t : ℝ)∈Ioo 0 T) (j : Fin 3) :
    UniformParentNestedSourceEnergy.secondLocal G c δ hδ u v hT orbitU orbitV k t
      (fun a' => UniformParentJointSourceRealization.source G c δ hδ u v hT orbitU orbitV k a' hJoint t ht) j a=
        secondLocal G c δ hδ u v orbitU orbitV k a j t := by
  apply (UniformParentJointSourceRealization.secondLocal_eq_image
    G c δ hδ u v hT orbitU orbitV k a hJoint t ht j).trans
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    change RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*(cutoff a j x)^2*
      IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1) ((orbit k a.1).image t) x=
        (cutoff a j x)^2*(RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*
          IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1) ((orbit k a.1).image t) x)
    ring)

include hJoint in
theorem first_bounds (k : Bool) (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T) :
    GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht.1≤
      ∑ a : Family,firstLocal G c δ hδ u v orbitU orbitV k a 0 t ∧
    ∀ j : Fin 3,(∑ a : Family,firstLocal G c δ hδ u v orbitU orbitV k a j t)≤
      (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*
        GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht.1 := by
  let Q := fun a : Family => UniformParentJointSourceRealization.source G c δ hδ u v hT orbitU orbitV k a hJoint t ht
  have hb := UniformParentNestedSourceEnergy.first_source_bounds G c δ hδ u v hT orbitU orbitV k t Q ht.1
  have he (j : Fin 3) :
      (∑ a : Family,UniformParentNestedSourceEnergy.firstLocal G c δ hδ u v hT orbitU orbitV k t Q j a)=
        ∑ a : Family,firstLocal G c δ hδ u v orbitU orbitV k a j t :=
    Finset.sum_congr rfl (fun a _ => source_first_eq G c δ hδ u v hT orbitU orbitV hJoint k a t ht j)
  exact ⟨hb.1.trans_eq (he 0),fun j => (he j).symm.trans_le (hb.2 j)⟩

include hJoint in
theorem second_bounds (k : Bool) (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T) :
    GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht.1≤
      ∑ a : Family,secondLocal G c δ hδ u v orbitU orbitV k a 0 t ∧
    ∀ j : Fin 3,(∑ a : Family,secondLocal G c δ hδ u v orbitU orbitV k a j t)≤
      (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*
        GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht.1 := by
  let Q := fun a : Family => UniformParentJointSourceRealization.source G c δ hδ u v hT orbitU orbitV k a hJoint t ht
  have hb := UniformParentNestedSourceEnergy.second_source_bounds G c δ hδ u v hT orbitU orbitV k t Q ht.1
  have he (j : Fin 3) :
      (∑ a : Family,UniformParentNestedSourceEnergy.secondLocal G c δ hδ u v hT orbitU orbitV k t Q j a)=
        ∑ a : Family,secondLocal G c δ hδ u v orbitU orbitV k a j t :=
    Finset.sum_congr rfl (fun a _ => source_second_eq G c δ hδ u v hT orbitU orbitV hJoint k a t ht j)
  exact ⟨hb.1.trans_eq (he 0),fun j => (he j).symm.trans_le (hb.2 j)⟩

end
end YangMillsUniqueness.Geometry.UniformParentLiteralCurvatureEnergy
