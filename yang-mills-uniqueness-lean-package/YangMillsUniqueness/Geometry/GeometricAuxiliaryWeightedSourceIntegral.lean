import YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarChoice
import YangMillsUniqueness.Geometry.ChartScalarTestExtension

/-! Actual coordinate/source integral matching on EXACT cubic-net balls.
The proper source may be any genuine source of the SAME constructed node.
The three/four cometrics are literal source densities; volume occurs once. -/
namespace YangMillsUniqueness.Geometry.GeometricAuxiliaryWeightedSourceIntegral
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
local notation "inside" => UniformParentCubicRealization.inside G c δ hδ u v
local notation "out" => GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV
local notation "hp" => GeometricAuxiliaryIntrinsicScalarEnergy.positive_orbit G c δ hδ u v orbitU orbitV
local notation "positive" => UniformParentCubicRealization.positive G c δ hδ u v
local notation "Yd" => GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity G c δ hδ u v hT orbitU orbitV
local notation "Zd" => GeometricAuxiliaryIntrinsicScalarEnergy.secondDensity G c δ hδ u v hT orbitU orbitV

def weight (a : Family) (κ : ContDiffBump (center a)) : M → ℝ :=
  ChartScalarTestExtension.pullback (CompactBundleCover.centers a.1) κ

variable (k : Bool) (a : UniformParentCubicRealization.Family G c δ hδ u v) (t : Icc (0 : ℝ) T)
  (Q : NodeSource ((GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV k a).node t))
  (κ : ContDiffBump (UniformParentCubicRealization.center G c δ hδ u v a))
local notation "pₐ" => CompactBundleCover.centers (Sigma.fst a)
local notation "parent" => CompactBundleCover.patches (Sigma.fst a)
local notation "sb" => GeometricBallSmoothEquation.patch G c (Sigma.fst a) (inside a)
local notation "μ" => RiemannianChartVolume.coordinateMeasure pₐ (ball (center a) (radius a))
local notation "W" => weight G c δ hδ u v a κ

theorem first_source_integrable (ht : 0<(t : ℝ)) :
    Integrable (firstSourceDensity (p := pₐ) Q.image) μ := by
  have hi := IntrinsicThreeTensorEnergyTransport.actual_native_energy_integrable pₐ (out k a) (hp k a)
    (positive a) parent (inside a) (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have he := GeometricSmoothSourceScalarOverlap.nativeFirst_source_ae pₐ (out k a) (hp k a) (positive a)
    parent (inside a) t ht Q
  exact hi.congr ((withDensity_absolutelyContinuous _ _).ae_eq he)

theorem second_source_integrable : Integrable (IntrinsicFourTensorEnergy.sourceDensity (p := pₐ) Q.image) μ :=
  IntrinsicFourTensorEnergy.source_coordinate_integrable parent (inside a) ((out k a).node t)
    Q.gauge Q.image Q.smooth Q.equation (positive a)

theorem cutoff_sq_bound (x : Domain) : ‖κ x^2‖≤1 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ κ.nonneg κ.le_one 2).trans_eq (by norm_num)

theorem weighted_first_integrable (ht : 0<(t : ℝ)) :
    Integrable (fun y => κ y^2*firstSourceDensity (p := pₐ) Q.image y) μ :=
  (first_source_integrable G c δ hδ u v hT orbitU orbitV k a t Q ht).bdd_mul (c := 1)
    (κ.continuous.pow 2).aestronglyMeasurable
    (Eventually.of_forall (cutoff_sq_bound G c δ hδ u v a κ))

theorem weighted_second_integrable :
    Integrable (fun y => κ y^2*IntrinsicFourTensorEnergy.sourceDensity (p := pₐ) Q.image y) μ :=
  (second_source_integrable G c δ hδ u v hT orbitU orbitV k a t Q).bdd_mul (c := 1)
    (κ.continuous.pow 2).aestronglyMeasurable
    (Eventually.of_forall (cutoff_sq_bound G c δ hδ u v a κ))

variable (hκ : tsupport κ⊆ball (UniformParentCubicRealization.center G c δ hδ u v a)
  (UniformParentCubicRealization.radius G c δ hδ u v a))

theorem weight_inverse {y : Domain} (hy : y∈ball (center a) (radius a)) :
    W ((chartAt Domain pₐ).symm y)=κ y :=
  ChartScalarTestExtension.pullback_inverse pₐ κ ((parent).patch_target (inside a hy))

include hκ in
theorem weight_zero_compl {x : M} (hx : x∉UniformParentCubicRealization.domain G c δ hδ u v a) : W x=0 := by
  by_cases hs : x∈(chartAt Domain pₐ).source
  · rw [weight,ChartScalarTestExtension.pullback_of_mem pₐ κ hs]
    apply image_eq_zero_of_notMem_tsupport
    intro hsupport
    exact hx ((sb).mem_region_iff.mpr ⟨hs,hκ hsupport⟩)
  · simp only [weight,ChartScalarTestExtension.pullback,indicator_of_notMem hs]

include hκ in
theorem first_integral_eq_global (ht : 0<(t : ℝ)) :
    (∫ y,κ y^2*firstSourceDensity (p := pₐ) Q.image y ∂μ)=
      ∫ x,W x^2*Yd k t ht x ∂RiemannianVolume.volume := by
  have hreal := RiemannianPatchIntegral.realization sb (fun x => W x^2*Yd k t ht x)
    (fun y => κ y^2*firstSourceDensity (p := pₐ) Q.image y)
    (weighted_first_integrable G c δ hδ u v hT orbitU orbitV k a t Q κ ht) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hx : (chartAt Domain pₐ).symm y∈(sb).region := ⟨y,hy,rfl⟩
      have hd := (GeometricAuxiliaryIntrinsicScalarChoice.density_eq_actual_source G c δ hδ u v hT orbitU orbitV
        k a.1 (inside a) (out k a) (hp k a) (positive a) t ht Q hx).1
      rw [(chartAt Domain pₐ).right_inv ((parent).patch_target (inside a hy))] at hd
      rw [weight_inverse G c δ hδ u v a κ hy,hd])
  have hz : ∀ x,x∉(sb).region → W x^2*Yd k t ht x=0 := by
    intro x hx
    rw [weight_zero_compl G c δ hδ u v a κ hκ hx,zero_pow (by decide : 2≠0),zero_mul]
  exact hreal.2.symm.trans (setIntegral_eq_integral_of_forall_compl_eq_zero hz)

include hκ in
theorem second_integral_eq_global (ht : 0<(t : ℝ)) :
    (∫ y,κ y^2*IntrinsicFourTensorEnergy.sourceDensity (p := pₐ) Q.image y ∂μ)=
      ∫ x,W x^2*Zd k t ht x ∂RiemannianVolume.volume := by
  have hreal := RiemannianPatchIntegral.realization sb (fun x => W x^2*Zd k t ht x)
    (fun y => κ y^2*IntrinsicFourTensorEnergy.sourceDensity (p := pₐ) Q.image y)
    (weighted_second_integrable G c δ hδ u v hT orbitU orbitV k a t Q κ) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hx : (chartAt Domain pₐ).symm y∈(sb).region := ⟨y,hy,rfl⟩
      have hd := (GeometricAuxiliaryIntrinsicScalarChoice.density_eq_actual_source G c δ hδ u v hT orbitU orbitV
        k a.1 (inside a) (out k a) (hp k a) (positive a) t ht Q hx).2
      rw [(chartAt Domain pₐ).right_inv ((parent).patch_target (inside a hy))] at hd
      rw [weight_inverse G c δ hδ u v a κ hy,hd])
  have hz : ∀ x,x∉(sb).region → W x^2*Zd k t ht x=0 := by
    intro x hx
    rw [weight_zero_compl G c δ hδ u v a κ hκ hx,zero_pow (by decide : 2≠0),zero_mul]
  exact hreal.2.symm.trans (setIntegral_eq_integral_of_forall_compl_eq_zero hz)

include hκ in
theorem first_coordinate_integral_eq_global (ht : 0<(t : ℝ)) :
    (∫ y,RiemannianChartVolume.density pₐ y*κ y^2*firstSourceDensity (p := pₐ) Q.image y
      ∂domainMeasure (ball (center a) (radius a)))=
      ∫ x,W x^2*Yd k t ht x ∂RiemannianVolume.volume := by
  rw [←first_integral_eq_global G c δ hδ u v hT orbitU orbitV k a t Q κ hκ ht,
    RiemannianChartVolume.coordinate_integral]
  exact integral_congr_ae (Eventually.of_forall (fun _ => by simp only [smul_eq_mul,mul_assoc]))

include hκ in
theorem second_coordinate_integral_eq_global (ht : 0<(t : ℝ)) :
    (∫ y,RiemannianChartVolume.density pₐ y*κ y^2*IntrinsicFourTensorEnergy.sourceDensity (p := pₐ) Q.image y
      ∂domainMeasure (ball (center a) (radius a)))=
      ∫ x,W x^2*Zd k t ht x ∂RiemannianVolume.volume := by
  rw [←second_integral_eq_global G c δ hδ u v hT orbitU orbitV k a t Q κ hκ ht,
    RiemannianChartVolume.coordinate_integral]
  exact integral_congr_ae (Eventually.of_forall (fun _ => by simp only [smul_eq_mul,mul_assoc]))

end
end YangMillsUniqueness.Geometry.GeometricAuxiliaryWeightedSourceIntegral
