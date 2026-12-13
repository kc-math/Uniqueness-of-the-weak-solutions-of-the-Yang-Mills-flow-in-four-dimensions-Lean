import YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarTime

/-! The literal global intrinsic scalar densities and energies do not depend
on the auxiliary smallness threshold, partner flow, source or output choices.
Coherence is proved using genuine SAME-flow overlaps, not assumed. -/
namespace YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarChoice
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
open GeometricAuxiliaryIntrinsicScalarEnergy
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

/-- Any genuine SAME-flow source on an actual ball gives the same global
scalar value at every point of that ball. -/
theorem density_eq_actual_source (k : Bool) (i : Index G c) {b : Domain} {r : ℝ}
    (hBU : ball b r⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
    {P₀ : DiscreteRelativeGenerator.Node G b r}
    (U : GeometricBallTemporalCoulomb.Output G c i hBU (flow G c u v k) hT P₀)
    (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
      (GeometricPhysicalBallPath.connectionPath G c i hBU (flow G c u v k) t))
    (hr : 0<r) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (Q : NodeSource (U.node t))
    {x : M} (hx : x∈(GeometricBallSmoothEquation.patch G c i hBU).region) :
    firstDensity G c δ hδ u v hT orbitU orbitV k t ht x=
      firstSourceDensity (p := CompactBundleCover.centers i) Q.image (chartAt Domain (CompactBundleCover.centers i) x) ∧
    secondDensity G c δ hδ u v hT orbitU orbitV k t ht x=
      IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers i) Q.image
        (chartAt Domain (CompactBundleCover.centers i) x) := by
  let a := GeometricAuxiliaryIntrinsicScalarEnergy.index G c δ hδ u v x
  have h := source_point_agreement G c a.1 i
    (UniformParentCubicRealization.inside G c δ hδ u v a) hBU (flow G c u v k)
    (output G c δ hδ u v hT orbitU orbitV k a) U
    (positive_orbit G c δ hδ u v orbitU orbitV k a) hpositive
    (UniformParentCubicRealization.positive G c δ hδ u v a) hr t ht
    (witness G c δ hδ u v hT orbitU orbitV k a t ht) Q
    (GeometricAuxiliaryIntrinsicScalarEnergy.index_mem G c δ hδ u v x) hx
  exact ⟨h.1.symm,h.2.symm⟩

section Left
variable (δ' : ℝ) (hδ' : 0<δ') (v' : Model.StruweTemporalSolution (setting G c) z T)
  (orbitU' : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV' : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v' i)

/-- Both families contain the SAME left flow, with independently chosen
partner flows, thresholds, proper source orbits and temporal outputs. -/
theorem left_density_independent (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (x : M) :
    firstDensity G c δ hδ u v hT orbitU orbitV false t ht x=
      firstDensity G c δ' hδ' u v' hT orbitU' orbitV' false t ht x ∧
    secondDensity G c δ hδ u v hT orbitU orbitV false t ht x=
      secondDensity G c δ' hδ' u v' hT orbitU' orbitV' false t ht x := by
  let a := GeometricAuxiliaryIntrinsicScalarEnergy.index G c δ' hδ' u v' x
  exact density_eq_actual_source G c δ hδ u v hT orbitU orbitV false a.1
    (UniformParentCubicRealization.inside G c δ' hδ' u v' a)
    (output G c δ' hδ' u v' hT orbitU' orbitV' false a)
    (positive_orbit G c δ' hδ' u v' orbitU' orbitV' false a)
    (UniformParentCubicRealization.positive G c δ' hδ' u v' a) t ht
    (witness G c δ' hδ' u v' hT orbitU' orbitV' false a t ht)
    (GeometricAuxiliaryIntrinsicScalarEnergy.index_mem G c δ' hδ' u v' x)

theorem left_firstEnergy_independent (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    firstEnergy G c δ hδ u v hT orbitU orbitV false t ht=
      firstEnergy G c δ' hδ' u v' hT orbitU' orbitV' false t ht :=
  integral_congr_ae (Eventually.of_forall (fun x =>
    (left_density_independent G c δ hδ u v hT orbitU orbitV δ' hδ' v' orbitU' orbitV' t ht x).1))

theorem left_secondEnergy_independent (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    secondEnergy G c δ hδ u v hT orbitU orbitV false t ht=
      secondEnergy G c δ' hδ' u v' hT orbitU' orbitV' false t ht :=
  integral_congr_ae (Eventually.of_forall (fun x =>
    (left_density_independent G c δ hδ u v hT orbitU orbitV δ' hδ' v' orbitU' orbitV' t ht x).2))

/-- Literal equality of real-time global energy functions, including the
common zero extension. This does not assert an initial trace. -/
theorem left_globalFirstEnergy_independent :
    GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV false=
      GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ' hδ' u v' hT orbitU' orbitV' false := by
  funext t
  by_cases ht : t∈Ioc 0 T
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,dite_eq_left ht]
    exact left_firstEnergy_independent G c δ hδ u v hT orbitU orbitV δ' hδ' v' orbitU' orbitV' ⟨t,ht.1.le,ht.2⟩ ht.1
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,dite_eq_right ht]

theorem left_globalSecondEnergy_independent :
    GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV false=
      GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ' hδ' u v' hT orbitU' orbitV' false := by
  funext t
  by_cases ht : t∈Ioc 0 T
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy,dite_eq_left ht]
    exact left_secondEnergy_independent G c δ hδ u v hT orbitU orbitV δ' hδ' v' orbitU' orbitV' ⟨t,ht.1.le,ht.2⟩ ht.1
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy,dite_eq_right ht]

end Left

section Right
variable (δ' : ℝ) (hδ' : 0<δ') (u' : Model.StruweTemporalSolution (setting G c) z T)
  (orbitU' : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u' i)
  (orbitV' : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

theorem right_density_independent (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (x : M) :
    firstDensity G c δ hδ u v hT orbitU orbitV true t ht x=
      firstDensity G c δ' hδ' u' v hT orbitU' orbitV' true t ht x ∧
    secondDensity G c δ hδ u v hT orbitU orbitV true t ht x=
      secondDensity G c δ' hδ' u' v hT orbitU' orbitV' true t ht x := by
  let a := GeometricAuxiliaryIntrinsicScalarEnergy.index G c δ' hδ' u' v x
  exact density_eq_actual_source G c δ hδ u v hT orbitU orbitV true a.1
    (UniformParentCubicRealization.inside G c δ' hδ' u' v a)
    (output G c δ' hδ' u' v hT orbitU' orbitV' true a)
    (positive_orbit G c δ' hδ' u' v orbitU' orbitV' true a)
    (UniformParentCubicRealization.positive G c δ' hδ' u' v a) t ht
    (witness G c δ' hδ' u' v hT orbitU' orbitV' true a t ht)
    (GeometricAuxiliaryIntrinsicScalarEnergy.index_mem G c δ' hδ' u' v x)

theorem right_firstEnergy_independent (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    firstEnergy G c δ hδ u v hT orbitU orbitV true t ht=
      firstEnergy G c δ' hδ' u' v hT orbitU' orbitV' true t ht :=
  integral_congr_ae (Eventually.of_forall (fun x =>
    (right_density_independent G c δ hδ u v hT orbitU orbitV δ' hδ' u' orbitU' orbitV' t ht x).1))

theorem right_secondEnergy_independent (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    secondEnergy G c δ hδ u v hT orbitU orbitV true t ht=
      secondEnergy G c δ' hδ' u' v hT orbitU' orbitV' true t ht :=
  integral_congr_ae (Eventually.of_forall (fun x =>
    (right_density_independent G c δ hδ u v hT orbitU orbitV δ' hδ' u' orbitU' orbitV' t ht x).2))

theorem right_globalFirstEnergy_independent :
    GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV true=
      GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ' hδ' u' v hT orbitU' orbitV' true := by
  funext t
  by_cases ht : t∈Ioc 0 T
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,dite_eq_left ht]
    exact right_firstEnergy_independent G c δ hδ u v hT orbitU orbitV δ' hδ' u' orbitU' orbitV' ⟨t,ht.1.le,ht.2⟩ ht.1
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,dite_eq_right ht]

theorem right_globalSecondEnergy_independent :
    GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV true=
      GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ' hδ' u' v hT orbitU' orbitV' true := by
  funext t
  by_cases ht : t∈Ioc 0 T
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy,dite_eq_left ht]
    exact right_secondEnergy_independent G c δ hδ u v hT orbitU orbitV δ' hδ' u' orbitU' orbitV' ⟨t,ht.1.le,ht.2⟩ ht.1
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy,dite_eq_right ht]

end Right

section Threshold
variable (δ' : ℝ) (hδ' : 0<δ')
  (orbitU' : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV' : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

theorem globalFirstEnergy_independent_threshold (k : Bool) :
    GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV k=
      GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ' hδ' u v hT orbitU' orbitV' k := by
  cases k with
  | false => exact left_globalFirstEnergy_independent G c δ hδ u v hT orbitU orbitV δ' hδ' v orbitU' orbitV'
  | true => exact right_globalFirstEnergy_independent G c δ hδ u v hT orbitU orbitV δ' hδ' u orbitU' orbitV'

theorem globalSecondEnergy_independent_threshold (k : Bool) :
    GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV k=
      GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ' hδ' u v hT orbitU' orbitV' k := by
  cases k with
  | false => exact left_globalSecondEnergy_independent G c δ hδ u v hT orbitU orbitV δ' hδ' v orbitU' orbitV'
  | true => exact right_globalSecondEnergy_independent G c δ hδ u v hT orbitU orbitV δ' hδ' u orbitU' orbitV'
end Threshold

end
end YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarChoice
