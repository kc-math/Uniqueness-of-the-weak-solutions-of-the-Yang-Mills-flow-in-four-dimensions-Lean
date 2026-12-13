import YangMillsUniqueness.Geometry.GeometricCommonPhysicalCurvatureCutoff
import YangMillsUniqueness.Analysis.HilbertTripleDifferenceEnergy
import YangMillsUniqueness.Geometry.GeometricCurvatureTestTimeEvolution

/-! The SAME local physical curvature difference has actual H1 and
H1-dual L2 time classes. Both classes are constructed from the two
outputs with one genuine cutoff, with no physical H1 input or initial
H1 trace. The native curvature difference has zero initial L2 value. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureDifferenceLocal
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

def curvature (j k : Fin 4) (t : ℝ) : GlobalSobolevGraph.Value rank :=
  GeometricPhysicalCurvatureH1Local.curvature G c i hBU u U φ j k t-
    GeometricPhysicalCurvatureH1Local.curvature G c i hBU v V φ j k t

theorem curvature_eq_cutoff_difference (j k : Fin 4) (t : ℝ) :
    curvature G c i hBU u v U V φ j k t=
      LocalizedCurvatureDualPairing.cutoffL (rank := rank) b r (BumpScalarProductData.data φ) j k
        (GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t) :=
  (map_sub _ _ _).symm

theorem continuous_curvature (j k : Fin 4) : Continuous (curvature G c i hBU u v U V φ j k) :=
  (GeometricPhysicalCurvatureH1Local.continuous_curvature G c i hBU u U φ j k).sub
    (GeometricPhysicalCurvatureH1Local.continuous_curvature G c i hBU v V φ j k)

theorem curvature_initial (hr : 0<r) (j k : Fin 4) :
    curvature G c i hBU u v U V φ j k 0=0 := by
  rw [curvature_eq_cutoff_difference,GeometricCurvatureTestTimeEvolution.difference_initial G c i hBU u v U V hr,map_zero]

include hφU in
theorem curvature_ae (j k : Fin 4) (t : ℝ) :
    curvature G c i hBU u v U V φ j k t =ᵐ[volume]
      fun x => φ x • GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t x j k := by
  rw [curvature_eq_cutoff_difference]
  exact LocalizedCurvatureDualPairing.cutoffL_ae b r (BumpScalarProductData.data φ)
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d φ hφU) j k _

def rate (j k : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  GeometricPhysicalCurvatureEnergyLocal.rate G c i hBU u U d φ hφU j k t-
    GeometricPhysicalCurvatureEnergyLocal.rate G c i hBU v V d φ hφV j k t

def rateClass (j k : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2
    (volume.restrict (Icc (0 : ℝ) T)) :=
  GeometricPhysicalCurvatureEnergyLocal.rateClass G c i hBU u U d φ hφU j k-
    GeometricPhysicalCurvatureEnergyLocal.rateClass G c i hBU v V d φ hφV j k

theorem rateClass_ae (j k : Fin 4) : rateClass G c i hBU u v U V d φ hφU hφV j k =ᵐ[
    volume.restrict (Icc (0 : ℝ) T)] rate G c i hBU u v U V d φ hφU hφV j k := by
  filter_upwards [Lp.coeFn_sub
    (GeometricPhysicalCurvatureEnergyLocal.rateClass G c i hBU u U d φ hφU j k)
    (GeometricPhysicalCurvatureEnergyLocal.rateClass G c i hBU v V d φ hφV j k),
    ConstructedLocalizedCurvatureDualPrimitive.rateClass_ae U (BumpScalarProductData.data φ)
      (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d φ hφU) j k,
    ConstructedLocalizedCurvatureDualPrimitive.rateClass_ae V (BumpScalarProductData.data φ)
      (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU v V d φ hφV) j k] with t he hU hV
  exact he.trans (congrArg₂ (fun x y : StrongDual ℝ (GlobalSobolevGraph.Space rank) => x-y) hU hV)

theorem norm_rateClass_le (j k : Fin 4) : ‖rateClass G c i hBU u v U V d φ hφU hφV j k‖≤
    ‖GeometricPhysicalCurvatureEnergyLocal.rateClass G c i hBU u U d φ hφU j k‖+
    ‖GeometricPhysicalCurvatureEnergyLocal.rateClass G c i hBU v V d φ hφV j k‖ := norm_sub_le _ _

theorem primitive_rateClass (hr : 0<r) (j k : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    HilbertTripleDuality.pivot (GlobalSobolevGraph.value (rank := rank))
        (curvature G c i hBU u v U V φ j k t)-
      HilbertTripleDuality.pivot (GlobalSobolevGraph.value (rank := rank))
        (curvature G c i hBU u v U V φ j k 0)=
      ∫ s in 0..t,rateClass G c i hBU u v U V d φ hφU hφV j k s :=
  HilbertTripleDifferenceEnergy.primitive_sub (GlobalSobolevGraph.value (rank := rank))
    (GeometricPhysicalCurvatureH1Local.curvature G c i hBU u U φ j k)
    (GeometricPhysicalCurvatureH1Local.curvature G c i hBU v V φ j k)
    (GeometricPhysicalCurvatureEnergyLocal.rateClass G c i hBU u U d φ hφU j k)
    (GeometricPhysicalCurvatureEnergyLocal.rateClass G c i hBU v V d φ hφV j k)
    (fun _ ht => ConstructedLocalizedCurvatureEnergy.primitive_rateClass U (BumpScalarProductData.data φ)
      (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d φ hφU) hr j k ht)
    (fun _ ht => ConstructedLocalizedCurvatureEnergy.primitive_rateClass V (BumpScalarProductData.data φ)
      (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU v V d φ hφV) hr j k ht) ht

variable (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)

def path (j k : Fin 4) (t : ℝ) : GlobalSobolevGraph.Space rank :=
  GeometricPhysicalCurvatureH1Local.path G c i hBU u U d φ hφU hpositiveU hr j k t-
    GeometricPhysicalCurvatureH1Local.path G c i hBU v V d φ hφV hpositiveV hr j k t

theorem value_path {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    GlobalSobolevGraph.value (path G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t)=
      curvature G c i hBU u v U V φ j k t := by
  change GlobalSobolevGraph.value (_-_)=_
  rw [map_sub,GeometricPhysicalCurvatureH1Local.value_path G c i hBU u U d φ hφU hpositiveU hr ht,
    GeometricPhysicalCurvatureH1Local.value_path G c i hBU v V d φ hφV hpositiveV hr ht]
  rfl

def spaceTimeClass (j k : Fin 4) : Lp (GlobalSobolevGraph.Space rank) 2
    (volume.restrict (Icc (0 : ℝ) T)) :=
  GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u U d φ hφU hpositiveU hr j k-
    GeometricPhysicalCurvatureH1Local.closedClass G c i hBU v V d φ hφV hpositiveV hr j k

theorem spaceTimeClass_ae (j k : Fin 4) :
    spaceTimeClass G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k =ᵐ[
      volume.restrict (Icc (0 : ℝ) T)] path G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k := by
  filter_upwards [Lp.coeFn_sub
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u U d φ hφU hpositiveU hr j k)
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU v V d φ hφV hpositiveV hr j k),
    GeometricPhysicalCurvatureH1Local.closedClass_ae G c i hBU u U d φ hφU hpositiveU hr j k,
    GeometricPhysicalCurvatureH1Local.closedClass_ae G c i hBU v V d φ hφV hpositiveV hr j k] with t he hU hV
  exact he.trans (congrArg₂ (fun x y : GlobalSobolevGraph.Space rank => x-y) hU hV)

theorem value_spaceTimeClass_ae (j k : Fin 4) :
    (fun t => GlobalSobolevGraph.value (spaceTimeClass G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t)) =ᵐ[
      volume.restrict (Icc (0 : ℝ) T)] curvature G c i hBU u v U V φ j k :=
  HilbertTripleDifferenceEnergy.value_sub_ae (GlobalSobolevGraph.value (rank := rank))
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u U d φ hφU hpositiveU hr j k)
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU v V d φ hφV hpositiveV hr j k)
    (GeometricPhysicalCurvatureH1Local.curvature G c i hBU u U φ j k)
    (GeometricPhysicalCurvatureH1Local.curvature G c i hBU v V φ j k)
    (GeometricPhysicalCurvatureH1Local.value_closedClass_ae G c i hBU u U d φ hφU hpositiveU hr j k)
    (GeometricPhysicalCurvatureH1Local.value_closedClass_ae G c i hBU v V d φ hφV hpositiveV hr j k)

theorem norm_spaceTimeClass_le (j k : Fin 4) :
    ‖spaceTimeClass G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k‖≤
      ‖GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u U d φ hφU hpositiveU hr j k‖+
      ‖GeometricPhysicalCurvatureH1Local.closedClass G c i hBU v V d φ hφV hpositiveV hr j k‖ := norm_sub_le _ _

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureDifferenceLocal
