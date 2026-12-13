import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureH1Local
import YangMillsUniqueness.Spatial.CompactNativeSobolevGraph
import YangMillsUniqueness.Analysis.ConstructedCurvatureGradientFields

/-! The SAME constructed physical cutoff H1 curvature path has its
literal native cutoff gradient. The equality follows from actual weak
gradient uniqueness, rather than from a new derivative premise. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureCutoffGradient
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


variable {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image)
variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hr : 0<r)

local notation "P" => GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr
local notation "qF" => ConstructedPositiveCurvatureRegularity.component O
local notation "DF" => ConstructedCurvatureGradientFields.gradient O hpositive hr
local notation "hφB" => GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ

theorem value_native {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    GlobalSobolevGraph.value (P j k t) =ᵐ[volume] fun x => φ x • qF j k t x := by
  have hv := GeometricPhysicalCurvatureH1Local.value_path G c i hBU u O d φ hφ hpositive hr ht j k
  have hh := CompactNativeSobolevGraph.cutoff_congr φ hφB measurableSet_ball
    (qF j k t) (fun x => (O.node (projIcc 0 T hT.le t)).connection.curvature x j k)
    (ConstructedPositiveCurvatureRegularity.component_ae O j k t)
  have hvAE : GlobalSobolevGraph.value (P j k t) =ᵐ[volume]
      GeometricPhysicalCurvatureH1Local.curvature G c i hBU u O φ j k t :=
    Eventually.of_forall (fun x => congrArg (fun Q : GlobalSobolevGraph.Value rank => Q x) hv)
  exact hvAE.trans
    ((ConstructedLocalizedCurvatureDualPrimitive.curvature_ae O (BumpScalarProductData.data φ) hφB j k t).trans (EventuallyEq.symm hh))

theorem path_identification {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    P j k t=CompactNativeSobolevGraph.operator φ hφB measurableSet_ball
      (CompactNativeSobolevGraph.ofWeakGradient (qF j k t) (DF j k t)
        (ConstructedCurvatureGradientFields.gradient_at O hpositive hr ht j k)) :=
  CompactNativeSobolevGraph.eq_of_value_ae φ hφB measurableSet_ball (qF j k t) (DF j k t)
    (ConstructedCurvatureGradientFields.gradient_at O hpositive hr ht j k) (P j k t)
    (value_native G c i hBU u O d φ hφ hpositive hr ht j k)

theorem gradient_native {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    GlobalSobolevGraph.gradient (P j k t) =ᵐ[volume] WeakCutoff.cutoffGradient φ (qF j k t) (DF j k t) :=
  CompactNativeSobolevGraph.gradient_of_value_ae φ hφB measurableSet_ball (qF j k t) (DF j k t)
    (ConstructedCurvatureGradientFields.gradient_at O hpositive hr ht j k) (P j k t)
    (value_native G c i hBU u O d φ hφ hpositive hr ht j k)

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureCutoffGradient
