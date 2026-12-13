import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureH1Local
import YangMillsUniqueness.Analysis.ConstructedLocalizedCurvatureEnergy

/-! Actual energy testing of the SAME locally cut off physical curvature.
The physical H1 time class is constructed by inverse chart transport;
it is not an extra hypothesis. Initial and terminal energy use only
continuity in L2. The literal localized dual rate is retained. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureEnergyLocal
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
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)



def canonicalCutoff : ContDiffBump (chartAt Domain (CompactBundleCover.centers i) q) :=
  InverseC2ChartWindow.cutoff (GeometricNormalizedNativeComponents.window G c i hBU u O d)
    (GeometricNormalizedNativeComponents.center_image G c i hBU u O d)

theorem canonical_support : tsupport (canonicalCutoff G c i hBU u O d)⊆
    (GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image :=
  InverseC2ChartWindow.cutoff_support _ (GeometricNormalizedNativeComponents.center_image G c i hBU u O d)

theorem canonical_one : canonicalCutoff G c i hBU u O d (chartAt Domain (CompactBundleCover.centers i) q)=1 :=
  InverseC2ChartWindow.cutoff_one _ (GeometricNormalizedNativeComponents.center_image G c i hBU u O d)

variable {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image)

def rate (j k : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  ConstructedLocalizedCurvatureDualPrimitive.rate O (BumpScalarProductData.data φ)
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ) j k t

def rateClass (j k : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2
    (volume.restrict (Icc (0 : ℝ) T)) :=
  ConstructedLocalizedCurvatureDualPrimitive.rateClass O (BumpScalarProductData.data φ)
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ) j k

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hr : 0<r)

theorem paired_rate_ae (j k : Fin 4) :
    (fun t => rateClass G c i hBU u O d φ hφ j k t
      (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u O d φ hφ hpositive hr j k t)) =ᵐ[
        volume.restrict (Icc (0 : ℝ) T)] fun t => rate G c i hBU u O d φ hφ j k t
          (GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr j k t) := by
  filter_upwards [ConstructedLocalizedCurvatureDualPrimitive.rateClass_ae O (BumpScalarProductData.data φ)
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ) j k,
    GeometricPhysicalCurvatureH1Local.closedClass_ae G c i hBU u O d φ hφ hpositive hr j k] with t hR hQ
  exact congrArg₂ (fun (L : StrongDual ℝ (GlobalSobolevGraph.Space rank)) (z : GlobalSobolevGraph.Space rank) => L z) hR hQ

theorem integrable_energy_rate (j k : Fin 4) :
    IntegrableOn (fun t => rate G c i hBU u O d φ hφ j k t
      (GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr j k t)) (Icc 0 T) :=
  (HilbertTripleWeakEnergy.integrable_rate
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u O d φ hφ hpositive hr j k)
    (rateClass G c i hBU u O d φ hφ j k)).congr
      (paired_rate_ae G c i hBU u O d φ hφ hpositive hr j k)

theorem energy_between (j k : Fin 4) {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
    ‖GeometricPhysicalCurvatureH1Local.curvature G c i hBU u O φ j k t‖^2-
      ‖GeometricPhysicalCurvatureH1Local.curvature G c i hBU u O φ j k s‖^2=
        2*∫ a in s..t,rateClass G c i hBU u O d φ hφ j k a
          (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u O d φ hφ hpositive hr j k a) :=
  ConstructedLocalizedCurvatureEnergy.energy_between O (BumpScalarProductData.data φ)
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ) hr j k
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u O d φ hφ hpositive hr j k)
    (GeometricPhysicalCurvatureH1Local.value_closedClass_ae G c i hBU u O d φ hφ hpositive hr j k) hs ht

theorem energy_ordered (j k : Fin 4) {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) (hst : s≤t) :
    ‖GeometricPhysicalCurvatureH1Local.curvature G c i hBU u O φ j k t‖^2-
      ‖GeometricPhysicalCurvatureH1Local.curvature G c i hBU u O φ j k s‖^2=
        2*∫ a in Icc s t,rate G c i hBU u O d φ hφ j k a
          (GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr j k a) := by
  have he := energy_between G c i hBU u O d φ hφ hpositive hr j k hs ht
  rw [intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc] at he
  exact he.trans (congrArg (fun x : ℝ => 2*x) (integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2)
      (paired_rate_ae G c i hBU u O d φ hφ hpositive hr j k))))

include hφ hpositive hr in
theorem energy_absolutelyContinuous (j k : Fin 4) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
      (fun t => ‖GeometricPhysicalCurvatureH1Local.curvature G c i hBU u O φ j k t‖^2) 0 T :=
  ConstructedLocalizedCurvatureEnergy.energy_absolutelyContinuous O (BumpScalarProductData.data φ)
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ) hr j k
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u O d φ hφ hpositive hr j k)
    (GeometricPhysicalCurvatureH1Local.value_closedClass_ae G c i hBU u O d φ hφ hpositive hr j k)

omit φ hφ in
include hpositive hr in
theorem exists_energy_cutoff (j k : Fin 4) :
    ∃ ψ : ContDiffBump (chartAt Domain (CompactBundleCover.centers i) q),
      ψ (chartAt Domain (CompactBundleCover.centers i) q)=1 ∧
      tsupport ψ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image ∧
      PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
        (fun t => ‖GeometricPhysicalCurvatureH1Local.curvature G c i hBU u O ψ j k t‖^2) 0 T :=
  ⟨canonicalCutoff G c i hBU u O d,canonical_one G c i hBU u O d,canonical_support G c i hBU u O d,
    energy_absolutelyContinuous G c i hBU u O d (canonicalCutoff G c i hBU u O d)
      (canonical_support G c i hBU u O d) hpositive hr j k⟩

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureEnergyLocal
