import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureDifferenceLocal

/-! Actual zero-initial local physical curvature-difference energy.
One genuine common cutoff is constructed for the two outputs. Its
spatial H1 and dual time classes refer to the SAME native difference.
The literal dual rate retains all differentiated-cutoff terms. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureDifferenceEnergyLocal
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
  {a : Domain} (φ : ContDiffBump a)
  (hφU : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u U d).toWindow.image)
  (hφV : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU v V d).toWindow.image)
  (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)

local notation "C" => GeometricPhysicalCurvatureDifferenceLocal.curvature G c i hBU u v U V φ
local notation "Q" => GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr
local notation "R" => GeometricPhysicalCurvatureDifferenceLocal.rateClass G c i hBU u v U V d φ hφU hφV
local notation "P" => GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr
local notation "raw" => GeometricPhysicalCurvatureDifferenceLocal.rate G c i hBU u v U V d φ hφU hφV

theorem paired_rate_ae (j k : Fin 4) : (fun t => R j k t (Q j k t)) =ᵐ[
    volume.restrict (Icc (0 : ℝ) T)] fun t => raw j k t (P j k t) := by
  filter_upwards [GeometricPhysicalCurvatureDifferenceLocal.rateClass_ae G c i hBU u v U V d φ hφU hφV j k,
    GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k] with t hR hQ
  exact congrArg₂ (fun (L : StrongDual ℝ (GlobalSobolevGraph.Space rank)) (z : GlobalSobolevGraph.Space rank) => L z) hR hQ

theorem integrable_energy_rate (j k : Fin 4) : IntegrableOn (fun t => raw j k t (P j k t)) (Icc 0 T) :=
  (HilbertTripleWeakEnergy.integrable_rate (Q j k) (R j k)).congr
    (paired_rate_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)

theorem energy_between (j k : Fin 4) {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
    ‖C j k t‖^2-‖C j k s‖^2=2*∫ a in s..t,R j k a (Q j k a) :=
  HilbertTripleEnergy.energy_between (GlobalSobolevGraph.value (rank := rank)) _
    (GeometricPhysicalCurvatureDifferenceLocal.continuous_curvature G c i hBU u v U V φ j k).continuousOn
    (Q j k) (R j k)
    (GeometricPhysicalCurvatureDifferenceLocal.value_spaceTimeClass_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
    (fun _ ht => GeometricPhysicalCurvatureDifferenceLocal.primitive_rateClass G c i hBU u v U V d φ hφU hφV hr j k ht)
    hT hs ht

theorem energy_ordered (j k : Fin 4) {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) (hst : s≤t) :
    ‖C j k t‖^2-‖C j k s‖^2=2*∫ a in Icc s t,raw j k a (P j k a) := by
  have he := energy_between G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k hs ht
  rw [intervalIntegral.integral_of_le hst,←integral_Icc_eq_integral_Ioc] at he
  exact he.trans (congrArg (fun x : ℝ => 2*x) (integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2)
      (paired_rate_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k))))

theorem energy_zero_initial (j k : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    ‖C j k t‖^2=2*∫ a in Icc 0 t,raw j k a (P j k a) := by
  have he := energy_ordered G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k
    (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩) ht ht.1
  simpa only [GeometricPhysicalCurvatureDifferenceLocal.curvature_initial G c i hBU u v U V φ hr j k,
    norm_zero,zero_pow (by norm_num : (2 : ℕ)≠0),sub_zero] using he

include hφU hφV hpositiveU hpositiveV hr in
theorem energy_absolutelyContinuous (j k : Fin 4) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (fun t => ‖C j k t‖^2) 0 T :=
  HilbertTripleEnergy.energy_absolutelyContinuous (GlobalSobolevGraph.value (rank := rank)) _
    (GeometricPhysicalCurvatureDifferenceLocal.continuous_curvature G c i hBU u v U V φ j k).continuousOn
    (Q j k) (R j k)
    (GeometricPhysicalCurvatureDifferenceLocal.value_spaceTimeClass_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
    (fun _ ht => GeometricPhysicalCurvatureDifferenceLocal.primitive_rateClass G c i hBU u v U V d φ hφU hφV hr j k ht) hT

omit φ hφU hφV in
include hpositiveU hpositiveV hr in
theorem exists_zero_initial_energy_cutoff (j k : Fin 4) :
    ∃ ψ : ContDiffBump (chartAt Domain (CompactBundleCover.centers i) q),
      ∃ hψU : tsupport ψ⊆(GeometricNormalizedNativeComponents.window G c i hBU u U d).toWindow.image,
      ∃ hψV : tsupport ψ⊆(GeometricNormalizedNativeComponents.window G c i hBU v V d).toWindow.image,
      ψ (chartAt Domain (CompactBundleCover.centers i) q)=1 ∧
      PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
        (fun t => ‖GeometricPhysicalCurvatureDifferenceLocal.curvature G c i hBU u v U V ψ j k t‖^2) 0 T ∧
      ∀ t∈Icc 0 T,‖GeometricPhysicalCurvatureDifferenceLocal.curvature G c i hBU u v U V ψ j k t‖^2=
        2*∫ a in Icc 0 t,
          GeometricPhysicalCurvatureDifferenceLocal.rate G c i hBU u v U V d ψ hψU hψV j k a
          (GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d ψ hψU hψV hpositiveU hpositiveV hr j k a) := by
  refine ⟨GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d,
    GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d,
    GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d,
    GeometricCommonPhysicalCurvatureCutoff.one G c i hBU u v U V d,?_,?_⟩
  · exact energy_absolutelyContinuous G c i hBU u v U V d _
      (GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d)
      (GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d) hpositiveU hpositiveV hr j k
  · intro t ht
    exact energy_zero_initial G c i hBU u v U V d _
      (GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d)
      (GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d) hpositiveU hpositiveV hr j k ht

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureDifferenceEnergyLocal
