import YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarChoice

/-! Native intrinsic energies on any SAME-flow output ball are bounded by
the auxiliary global energies at every positive auxiliary threshold.
The ball is not required to belong to the auxiliary family. -/
namespace YangMillsUniqueness.Geometry.GeometricArbitraryBallCurvatureEnergy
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
  (k : Bool) (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU
    (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) hT P₀)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
      (GeometricPhysicalBallPath.connectionPath G c i hBU
        (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) t))
  (hr : 0<r) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (Q : NodeSource (O.node t))
local notation "p₀" => CompactBundleCover.centers i
local notation "s₀" => CompactBundleCover.patches i
local notation "sb" => GeometricBallSmoothEquation.patch G c i hBU
local notation "μ" => RiemannianChartVolume.coordinateMeasure p₀ (ball b r)
local notation "Yd" => GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity G c δ hδ u v hT orbitU orbitV k t ht
local notation "Zd" => GeometricAuxiliaryIntrinsicScalarEnergy.secondDensity G c δ hδ u v hT orbitU orbitV k t ht
local notation "Y" => GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht
local notation "Z" => GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht

include hr

include hpositive ht in
theorem first_source_integrable : Integrable (firstSourceDensity (p := p₀) Q.image) μ := by
  have hi := IntrinsicThreeTensorEnergyTransport.actual_native_energy_integrable p₀ O hpositive hr s₀ hBU
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have he := GeometricSmoothSourceScalarOverlap.nativeFirst_source_ae p₀ O hpositive hr s₀ hBU t ht Q
  exact hi.congr ((withDensity_absolutelyContinuous _ _).ae_eq he)

theorem second_source_integrable : Integrable (IntrinsicFourTensorEnergy.sourceDensity (p := p₀) Q.image) μ :=
  IntrinsicFourTensorEnergy.source_coordinate_integrable s₀ hBU (O.node t)
    Q.gauge Q.image Q.smooth Q.equation hr

include hpositive in
theorem first_source_integral_eq_restricted_global :
    (∫ y,firstSourceDensity (p := p₀) Q.image y ∂μ)=
      ∫ x in (sb).region,Yd x ∂RiemannianVolume.volume := by
  have h := RiemannianPatchIntegral.realization sb Yd (firstSourceDensity (p := p₀) Q.image)
    (first_source_integrable G c u v hT k i hBU O hpositive hr t ht Q) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hx : (chartAt Domain p₀).symm y∈(sb).region := ⟨y,hy,rfl⟩
      have hd := (GeometricAuxiliaryIntrinsicScalarChoice.density_eq_actual_source G c δ hδ u v hT
        orbitU orbitV k i hBU O hpositive hr t ht Q hx).1
      rwa [(chartAt Domain p₀).right_inv ((s₀).patch_target (hBU hy))] at hd)
  exact h.2.symm

include hpositive in
theorem second_source_integral_eq_restricted_global :
    (∫ y,IntrinsicFourTensorEnergy.sourceDensity (p := p₀) Q.image y ∂μ)=
      ∫ x in (sb).region,Zd x ∂RiemannianVolume.volume := by
  have h := RiemannianPatchIntegral.realization sb Zd (IntrinsicFourTensorEnergy.sourceDensity (p := p₀) Q.image)
    (second_source_integrable G c u v hT k i hBU O hr t Q) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hx : (chartAt Domain p₀).symm y∈(sb).region := ⟨y,hy,rfl⟩
      have hd := (GeometricAuxiliaryIntrinsicScalarChoice.density_eq_actual_source G c δ hδ u v hT
        orbitU orbitV k i hBU O hpositive hr t ht Q hx).2
      rwa [(chartAt Domain p₀).right_inv ((s₀).patch_target (hBU hy))] at hd)
  exact h.2.symm

include hpositive in
theorem first_source_energy_le_global :
    (∫ y,firstSourceDensity (p := p₀) Q.image y ∂μ)≤Y := by
  rw [first_source_integral_eq_restricted_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (fun x =>
      (GeometricAuxiliaryIntrinsicScalarEnergy.density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).1))
    (GeometricAuxiliaryIntrinsicScalarEnergy.first_integrable G c δ hδ u v hT orbitU orbitV k t ht)

include hpositive in
theorem second_source_energy_le_global :
    (∫ y,IntrinsicFourTensorEnergy.sourceDensity (p := p₀) Q.image y ∂μ)≤Z := by
  rw [second_source_integral_eq_restricted_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (fun x =>
      (GeometricAuxiliaryIntrinsicScalarEnergy.density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).2))
    (GeometricAuxiliaryIntrinsicScalarEnergy.second_integrable G c δ hδ u v hT orbitU orbitV k t ht)

/-- The native three-tensor retains both curvature-slot corrections. -/
theorem first_native_energy_eq_source :
    IntrinsicThreeTensorEnergyTransport.energy (p := p₀)
      (IntrinsicThreeTensorEnergyTransport.nodeArray s₀ hBU (O.node t) Q.gauge Q.image Q.smooth)=
      ∫ y,firstSourceDensity (p := p₀) Q.image y ∂μ := by
  rw [IntrinsicThreeTensorEnergyTransport.node_energy_eq_actual_integral]
  exact integral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_eq
    (nodeFirstDensity_source_ae s₀ hBU (O.node t) Q.gauge Q.image Q.smooth Q.equation hr))

include hpositive in
theorem first_native_energy_le_global :
    IntrinsicThreeTensorEnergyTransport.energy (p := p₀)
      (IntrinsicThreeTensorEnergyTransport.nodeArray s₀ hBU (O.node t) Q.gauge Q.image Q.smooth)≤Y := by
  rw [first_native_energy_eq_source G c u v hT k i hBU O hr t Q]
  exact first_source_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q

include hpositive in
theorem second_native_energy_le_global :
    IntrinsicFourTensorEnergy.energy (p := p₀)
      (IntrinsicFourTensorEnergy.nodeArray s₀ hBU (O.node t) Q.gauge Q.image Q.smooth)≤Z := by
  rw [IntrinsicFourTensorEnergy.node_energy_eq_source s₀ hBU (O.node t) Q.gauge Q.image Q.smooth Q.equation hr]
  exact second_source_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q

include hpositive in
theorem first_native_coercivity_le_global :
    ((s₀).densityLower/(s₀).traceBound^3)*(∑ k : Fin 4,∑ a : Fin 4,∑ j : Fin 4,
      ‖NodeIntrinsicCurvatureDerivative.firstMetric s₀ hBU (O.node t) Q.gauge Q.image Q.smooth a j k‖^2)≤Y :=
  (IntrinsicThreeTensorEnergyTransport.node_energy_bounds s₀ hBU (O.node t) Q.gauge Q.image Q.smooth).1.trans
    (first_native_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q)

include hpositive in
theorem second_native_coercivity_le_global :
    ((s₀).densityLower/(s₀).traceBound^4)*(∑ k : Fin 4,∑ a : Fin 4,∑ j : Fin 4,
      ‖NodeIntrinsicCurvatureDerivative.secondMetric s₀ hBU (O.node t) Q.gauge Q.image Q.smooth a j k‖^2)≤Z :=
  (IntrinsicFourTensorEnergy.node_energy_bounds s₀ hBU (O.node t) Q.gauge Q.image Q.smooth).1.trans
    (second_native_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q)

omit hr in
private theorem invert_coercivity {a b x y : ℝ} (ha : 0<a) (hb : 0<b)
    (h : (a/b)*x≤y) : x≤(b/a)*y := by
  have hh := mul_le_mul_of_nonneg_left h (div_pos hb ha).le
  calc
    x=(b/a)*((a/b)*x) := by field_simp [ne_of_gt ha,ne_of_gt hb]
    _≤(b/a)*y := hh

include hpositive in
theorem first_native_norm_sq_le_global :
    (∑ k : Fin 4,∑ a : Fin 4,∑ j : Fin 4,
      ‖NodeIntrinsicCurvatureDerivative.firstMetric s₀ hBU (O.node t) Q.gauge Q.image Q.smooth a j k‖^2)≤
      ((s₀).traceBound^3/(s₀).densityLower)*Y :=
  invert_coercivity (s₀).densityLower_pos (pow_pos (s₀).traceBound_pos 3)
    (first_native_coercivity_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q)

include hpositive in
theorem second_native_norm_sq_le_global :
    (∑ k : Fin 4,∑ a : Fin 4,∑ j : Fin 4,
      ‖NodeIntrinsicCurvatureDerivative.secondMetric s₀ hBU (O.node t) Q.gauge Q.image Q.smooth a j k‖^2)≤
      ((s₀).traceBound^4/(s₀).densityLower)*Z :=
  invert_coercivity (s₀).densityLower_pos (pow_pos (s₀).traceBound_pos 4)
    (second_native_coercivity_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q)

include hpositive in
theorem first_critical_energy_le_global :
    NodeIntrinsicCriticalSobolev.firstEnergy s₀ hBU (O.node t) Q.gauge Q.image Q.smooth≤
      ((s₀).traceBound^3/(s₀).densityLower)*Y := by
  have h := first_native_norm_sq_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q
  rw [IntrinsicThreeTensorEnergyTransport.sum_first_last] at h
  simpa only [NodeIntrinsicCriticalSobolev.firstEnergy,Fintype.sum_prod_type] using h

include hpositive in
theorem second_critical_energy_le_global :
    NodeIntrinsicCriticalSobolev.secondEnergy s₀ hBU (O.node t) Q.gauge Q.image Q.smooth≤
      ((s₀).traceBound^4/(s₀).densityLower)*Z := by
  have h := second_native_norm_sq_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hpositive hr t ht Q
  rw [IntrinsicThreeTensorEnergyTransport.sum_first_last] at h
  simpa only [NodeIntrinsicCriticalSobolev.secondEnergy,Fintype.sum_prod_type] using h

omit hr

include orbitU orbitV ht in
theorem positive_from_orbit :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
      (GeometricPhysicalBallPath.connectionPath G c i hBU
        (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) t) := by
  let o := GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV k i
  exact GeometricPhysicalBallSmoothOrbit.positive_representative G c i hBU
    (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k)
    o.gauge.value.val o.gauge.derivative o.gauge.weak_gradient o.gauge.value.property
    o.open_domain o.compact_within o.image o.smooth o.lie o.equation t ht

/-- A genuine source of the arbitrary node, constructed from its retained
proper orbit. No auxiliary-family membership or joint-time hypothesis. -/
def retainedSource : NodeSource (O.node t) :=
  let o := GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV k i
  let C := UniformParentCubicRealization.source G c hT i hBU
    (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) o O t ht
  ⟨UniformParentCubicRealization.sourceGauge G c i hBU
    (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) o,C.image,C.smooth,C.lie,C.equation⟩

include hr in
theorem retained_first_energy_le_global :
    let Q₀ := retainedSource G c u v hT orbitU orbitV k i hBU O t ht
    NodeIntrinsicCriticalSobolev.firstEnergy s₀ hBU (O.node t) Q₀.gauge Q₀.image Q₀.smooth≤
      ((s₀).traceBound^3/(s₀).densityLower)*Y := by
  apply first_critical_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O _ hr t ht
  exact positive_from_orbit G c u v orbitU orbitV k i hBU

include hr in
theorem retained_second_energy_le_global :
    let Q₀ := retainedSource G c u v hT orbitU orbitV k i hBU O t ht
    NodeIntrinsicCriticalSobolev.secondEnergy s₀ hBU (O.node t) Q₀.gauge Q₀.image Q₀.smooth≤
      ((s₀).traceBound^4/(s₀).densityLower)*Z := by
  apply second_critical_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O _ hr t ht
  exact positive_from_orbit G c u v orbitU orbitV k i hBU

include hr in
theorem first_critical_energy_le_global_of_orbits :
    NodeIntrinsicCriticalSobolev.firstEnergy s₀ hBU (O.node t) Q.gauge Q.image Q.smooth≤
      ((s₀).traceBound^3/(s₀).densityLower)*Y :=
  first_critical_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O
    (positive_from_orbit G c u v orbitU orbitV k i hBU) hr t ht Q

include hr in
theorem second_critical_energy_le_global_of_orbits :
    NodeIntrinsicCriticalSobolev.secondEnergy s₀ hBU (O.node t) Q.gauge Q.image Q.smooth≤
      ((s₀).traceBound^4/(s₀).densityLower)*Z :=
  second_critical_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O
    (positive_from_orbit G c u v orbitU orbitV k i hBU) hr t ht Q

include hr in
theorem retained_quadratic_le_global :
    UniformParentCubicRealization.quadratic G c hT i hBU
      (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k)
      (GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV k i) O t ht≤
      ((s₀).traceBound^4/(s₀).densityLower)*Z+
        ((NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) s₀)^2+4/r^2)*
          (((s₀).traceBound^3/(s₀).densityLower)*Y) := by
  have h₁ := retained_first_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hr t ht
  have h₂ := retained_second_energy_le_global G c δ hδ u v hT orbitU orbitV k i hBU O hr t ht
  have hn : 0≤(NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) s₀)^2+4/r^2 :=
    add_nonneg (sq_nonneg _) (div_nonneg (by norm_num) (sq_nonneg _))
  simpa only [UniformParentCubicRealization.quadratic,retainedSource] using
    add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hn)

include hr in
/-- Whole-ball intrinsic critical first-derivative energy, for the same
arbitrary output and source, with smallness supplied by that output. -/
theorem critical_four_energy_le_global_of_orbits :
    NodeIntrinsicCriticalSobolev.criticalEnergy s₀ hBU (O.node t) Q.gauge Q.image Q.smooth Q.equation hr≤
      (12*(SmoothBallSobolev.smoothConstant : ℝ)^2)*
        (((s₀).traceBound^4/(s₀).densityLower)*Z+
          ((NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) s₀)^2+4/r^2)*
            (((s₀).traceBound^3/(s₀).densityLower)*Y)) := by
  have h := NodeIntrinsicCriticalSobolev.criticalEnergy_le_uniform s₀ hBU (O.node t)
    Q.gauge Q.image Q.smooth Q.equation hr (O.small t)
  have h₁ := first_critical_energy_le_global_of_orbits G c δ hδ u v hT orbitU orbitV k i hBU O hr t ht Q
  have h₂ := second_critical_energy_le_global_of_orbits G c δ hδ u v hT orbitU orbitV k i hBU O hr t ht Q
  have hn : 0≤(NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) s₀)^2+4/r^2 :=
    add_nonneg (sq_nonneg _) (div_nonneg (by norm_num) (sq_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hn))
    (mul_nonneg (by norm_num) (sq_nonneg _)))

end
end YangMillsUniqueness.Geometry.GeometricArbitraryBallCurvatureEnergy
