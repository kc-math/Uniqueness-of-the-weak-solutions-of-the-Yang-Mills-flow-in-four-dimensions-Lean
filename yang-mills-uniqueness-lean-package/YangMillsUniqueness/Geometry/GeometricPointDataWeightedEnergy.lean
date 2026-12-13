import YangMillsUniqueness.Geometry.GeometricPointDataCurvatureCoercivity
import YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlapTime
import YangMillsUniqueness.Geometry.GeometricSelectedCompactOverlap

/-! Actual weighted overlap energy for ANY two original PointData.
The native one-minus-zero sign and the SAME metric cutoff are explicit. -/
namespace YangMillsUniqueness.Geometry.GeometricPointDataWeightedEnergy
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ)

local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v

def outputs {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q) :
    ∀ k : Fin 2,GeometricBallTemporalCoulomb.Output G c D.ball.index D.ball.inside
      (flow k) hT D.pair.initial :=
  Fin.cases D.pair.left (fun m => by
    have hm : m=0 := Subsingleton.elim _ _
    subst m
    exact D.pair.right)

theorem outputs_zero {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q) :
    outputs G c u v hT cap D 0=D.pair.left := rfl

theorem outputs_one {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q) :
    outputs G c u v hT cap D 1=D.pair.right := rfl

def orbits (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
    (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i) :
    ∀ k : Fin 2,∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c (flow k) i :=
  Fin.cases orbitU (fun m => by
    have hm : m=0 := Subsingleton.elim _ _
    subst m
    exact orbitV)

variable {qL qR : M} (L : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap qL)
  (R : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap qR)
  (o : GeometricTemporalCurvatureOverlap.Overlap G c L.ball.index R.ball.index)
  (hwL : o.leftWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers L.ball.index) qL) L.ball.radius)
  (hwR : o.rightWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers R.ball.index) qR) R.ball.radius)

local notation "UL" => outputs G c u v hT cap L
local notation "UR" => outputs G c u v hT cap R
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local notation "χ" => GeometricFiniteTemporalCutoffCover.PointData.cutoff G c L
local notation "μR" => domainMeasure (ball (chartAt Domain (CompactBundleCover.centers R.ball.index) qR) R.ball.radius)
local notation "WRT" => GeometricWeightedCurvatureOverlap.rightTensor G c o R.ball.inside hwR flow UR χ

def commonWeightedRight : Lp (TensorFiber rank) 2 μR→L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure o.U) :=
  (C2TensorCutoffTransport.sourceMultiply wL χ (χ).continuous).comp
    (C2TensorPullCoercivity.tensorPull wR (Measure.restrict_mono hwR le_rfl))

theorem right_difference_eq_common (t : Icc (0 : ℝ) T) :
    WRT 1 t-WRT 0 t=commonWeightedRight G c u v hT cap L R o hwR
      (ConstructedGeneratorDifferenceFields.curvatureDifference R.pair.right R.pair.left t) := by
  have he : ConstructedGeneratorDifferenceFields.curvatureDifference R.pair.right R.pair.left t=
      ((UR 1).node t).connection.curvature-((UR 0).node t).connection.curvature := by
    simp only [ConstructedGeneratorDifferenceFields.curvatureDifference,
      projIcc_of_mem hT.le t.property,outputs_one,outputs_zero]
  rw [he]
  change C2TensorCutoffTransport.sourceMultiply wL χ (χ).continuous
      (C2ChartOneForm.principalPull wR hwR (((UR 1).node t).connection.curvature))-
    C2TensorCutoffTransport.sourceMultiply wL χ (χ).continuous
      (C2ChartOneForm.principalPull wR hwR (((UR 0).node t).connection.curvature))=
    C2TensorCutoffTransport.sourceMultiply wL χ (χ).continuous
      (C2ChartOneForm.principalPull wR hwR
        (((UR 1).node t).connection.curvature-((UR 0).node t).connection.curvature))
  rw [map_sub,map_sub]

theorem right_difference_eq_neg_common (t : Icc (0 : ℝ) T) :
    WRT 1 t-WRT 0 t= -commonWeightedRight G c u v hT cap L R o hwR
      (ConstructedGeneratorDifferenceFields.curvatureDifference R.pair.left R.pair.right t) := by
  rw [right_difference_eq_common G c u v hT cap L R o hwR t,
    GeometricPointDataCurvatureCoercivity.reverse_difference G c u v hT cap R t,map_neg]

theorem left_native_cutoff_eq (t : Icc (0 : ℝ) T) :
    SmoothBallMultiplier.multiply (chartAt Domain (CompactBundleCover.centers L.ball.index) qL)
      L.ball.radius χ (χ).continuous
      (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c L.ball.inside flow UL t)=
        GeometricPointDataCurvatureCoercivity.reverseNativeCutoff G c u v hT cap L t := by
  have he : GeometricCurvatureOverlapEnergy.nativeLeftDifference G c L.ball.inside flow UL t=
      ConstructedGeneratorDifferenceFields.curvatureDifference L.pair.right L.pair.left t := by
    simp only [GeometricCurvatureOverlapEnergy.nativeLeftDifference,
      ConstructedGeneratorDifferenceFields.curvatureDifference,
      projIcc_of_mem hT.le t.property,outputs_one,outputs_zero]
  exact congrArg (SmoothBallMultiplier.multiply
    (chartAt Domain (CompactBundleCover.centers L.ball.index) qL) L.ball.radius χ (χ).continuous) he

def comparisonConstant : ℝ := 2*(GeometricCurvatureOverlapEnergy.leftPullNorm G c o hwL)^2*
  (GeometricPointDataCurvatureCoercivity.coefficient G c u v hT cap L)⁻¹

theorem comparisonConstant_nonneg : 0≤comparisonConstant G c u v hT cap L R o hwL := by
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (inv_nonneg.mpr (GeometricPointDataCurvatureCoercivity.coefficient_pos G c u v hT cap L).le)

variable (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "OF" => orbits G c u v orbitU orbitV

set_option linter.defProp false in
def positive (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G
      (chartAt Domain (CompactBundleCover.centers L.ball.index) qL)
      (GeometricPhysicalBallPath.connectionPath G c L.ball.index L.ball.inside (flow 1) t) :=
  GeometricOpenOverlapTime.positive G c L.ball.inside flow OF t ht

def valueError (t : ℝ) : ℝ :=
  GeometricWeightedCurvatureOverlapTime.valueError G c o L.ball.inside R.ball.inside hwL hwR
    flow UL UR OF L.ball.positive t

theorem weighted_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖WRT 1 t-WRT 0 t‖^2≤comparisonConstant G c u v hT cap L R o hwL*
      GeometricPointDataCurvatureCoercivity.energy G c u v hT cap L t+
        valueError G c u v hT cap L R o hwL hwR orbitU orbitV t := by
  have he := GeometricWeightedCurvatureOverlapTime.native_energy_le G c o L.ball.inside R.ball.inside hwL hwR
    flow UL UR OF L.ball.positive χ R.ball.positive t ht
  rw [left_native_cutoff_eq G c u v hT cap L t] at he
  have hn := GeometricPointDataCurvatureCoercivity.norm_reverseNativeCutoff_sq_le G c u v hT cap L t
  exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (by norm_num) (sq_nonneg _))) _).trans_eq (by simp only [comparisonConstant,valueError];ring))

theorem common_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖commonWeightedRight G c u v hT cap L R o hwR
        (ConstructedGeneratorDifferenceFields.curvatureDifference R.pair.left R.pair.right t)‖^2≤
      comparisonConstant G c u v hT cap L R o hwL*
        GeometricPointDataCurvatureCoercivity.energy G c u v hT cap L t+
          valueError G c u v hT cap L R o hwL hwR orbitU orbitV t := by
  have he := weighted_energy_le G c u v hT cap L R o hwL hwR orbitU orbitV t ht
  rw [right_difference_eq_neg_common G c u v hT cap L R o hwR t,norm_neg] at he
  exact he

theorem valueError_nonneg (t : ℝ) : 0≤valueError G c u v hT cap L R o hwL hwR orbitU orbitV t :=
  GeometricWeightedCurvatureOverlapTime.valueError_nonneg G c o L.ball.inside R.ball.inside hwL hwR
    flow UL UR OF L.ball.positive t

theorem valueError_integrable {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    IntegrableOn (valueError G c u v hT cap L R o hwL hwR orbitU orbitV) (Icc 0 t) volume :=
  GeometricWeightedCurvatureOverlapTime.valueError_integrable G c o L.ball.inside R.ball.inside hwL hwR
    flow UL UR OF L.ball.positive hτ ht

theorem valueError_integral_le {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,valueError G c u v hT cap L R o hwL hwR orbitU orbitV s)≤
      64*(∫ s in Icc 0 t,GeometricOpenOverlapTime.source G c o L.ball.inside R.ball.inside flow UL UR s)*
        (∫ s in Icc 0 t,s*GeometricWeightedCurvatureOverlapTime.curvatureCoefficient G c o
          L.ball.inside hwL flow UL OF L.ball.positive s) :=
  GeometricWeightedCurvatureOverlapTime.valueError_integral_le G c o L.ball.inside R.ball.inside hwL hwR
    flow UL UR OF L.ball.positive hτ ht

end
end YangMillsUniqueness.Geometry.GeometricPointDataWeightedEnergy
