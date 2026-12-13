import YangMillsUniqueness.Geometry.GeometricNormalizedNativeComponents
import YangMillsUniqueness.Spatial.TwoFormCutoffInverseRecovery
import YangMillsUniqueness.Analysis.ConstructedLocalizedCurvatureDualPrimitive

/-! The SAME actual native physical curvature with a genuine local
physical cutoff has a constructed L2-time class in the complete global
H1 graph, obtained by actual inverse chart transport of the previously
proved normalized classes. No physical H1-time hypothesis is supplied. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureH1Local
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
private theorem norm_same_time_class {E : Type*} [NormedAddCommGroup E]
    {μ ν : Measure ℝ} (Q : Lp E 2 μ) (R : Lp E 2 ν) (f : ℝ → E)
    (hQ : Q =ᵐ[μ] f) (hR : R =ᵐ[ν] f) (hμ : μ=ν) : ‖Q‖=‖R‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae hQ,eLpNorm_congr_ae hR,hμ]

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
local notation "fw" => GeometricNormalizedNativeComponents.window G c i hBU u O d
local notation "hi" => GeometricNormalizedNativeComponents.inverse_smooth G c i hBU u O d
local notation "bw" => TwoFormCutoffInverseRecovery.inverseWindow fw hi
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

include hφ in
theorem cutoff_support_ball : tsupport (BumpScalarProductData.data φ).scalar.value⊆ball b r :=
  hφ.trans (GeometricNormalizedNativeComponents.image_ball G c i hBU u O d)

def curvature (j k : Fin 4) (t : ℝ) : GlobalSobolevGraph.Value rank :=
  ConstructedLocalizedCurvatureDualPrimitive.curvature O (BumpScalarProductData.data φ) j k t

theorem continuous_curvature (j k : Fin 4) : Continuous (curvature G c i hBU u O φ j k) :=
  (LocalizedCurvatureDualPairing.cutoffL (rank := rank) b r (BumpScalarProductData.data φ) j k).continuous.comp
    (ConstructedPositiveCurvatureRegularity.continuous_curvature O)

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hr : 0<r)

def path (j k : Fin 4) (t : ℝ) : GlobalSobolevGraph.Space rank :=
  TwoFormCutoffH1Operator.operator bw hi φ hφ j k
    (GeometricNormalizedNativeComponents.fields G c i hBU u O d hpositive hr t)

theorem value_path {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    GlobalSobolevGraph.value (path G c i hBU u O d φ hφ hpositive hr j k t)=curvature G c i hBU u O φ j k t := by
  apply Lp.ext
  have he := TwoFormCutoffInverseRecovery.value_recovery fw hi φ hφ
    (GeometricNormalizedNativeComponents.fields G c i hBU u O d hpositive hr t)
    (fun x => (O.node (projIcc 0 T hT.le t)).connection.curvature x)
    (fun z => GeometricNormalizedNativeComponents.fields_value_ae G c i hBU u O d hpositive hr ht z) j k
  exact he.trans (ConstructedLocalizedCurvatureDualPrimitive.curvature_ae O (BumpScalarProductData.data φ)
    (cutoff_support_ball G c i hBU u O d φ hφ) j k t).symm

def spaceTimeClass (j k : Fin 4) : Lp (GlobalSobolevGraph.Space rank) 2 ν :=
  TwoFormCutoffH1Operator.timeClass bw hi φ hφ ν j k
    (fun z => GeometricNormalizedSobolevTime.spaceTimeClass G c i hBU u O d hpositive hr z.1 z.2)

theorem spaceTimeClass_ae (j k : Fin 4) : spaceTimeClass G c i hBU u O d φ hφ hpositive hr j k =ᵐ[ν]
    path G c i hBU u O d φ hφ hpositive hr j k :=
  TwoFormCutoffH1Operator.timeClass_ae bw hi φ hφ ν j k _ _
    (fun z => GeometricNormalizedSobolevTime.spaceTimeClass_ae G c i hBU u O d hpositive hr z.1 z.2)

theorem path_memLp (j k : Fin 4) : MemLp (path G c i hBU u O d φ hφ hpositive hr j k) 2 ν :=
  MemLp.ae_eq (spaceTimeClass_ae G c i hBU u O d φ hφ hpositive hr j k)
    (Lp.memLp (spaceTimeClass G c i hBU u O d φ hφ hpositive hr j k))

theorem norm_spaceTimeClass_le (j k : Fin 4) :
    ‖spaceTimeClass G c i hBU u O d φ hφ hpositive hr j k‖≤
      ∑ z : TwoFormCutoffH1Operator.Pair,TwoFormCutoffH1Operator.scalarBound (rank := rank) bw hi φ hφ j k z*
        ‖GeometricNormalizedSobolevTime.spaceTimeClass G c i hBU u O d hpositive hr z.1 z.2‖ :=
  TwoFormCutoffH1Operator.norm_timeClass_le bw hi φ hφ ν j k _

theorem path_memLp_closed (j k : Fin 4) : MemLp (path G c i hBU u O d φ hφ hpositive hr j k) 2
    (volume.restrict (Icc (0 : ℝ) T)) := by
  have he := path_memLp G c i hBU u O d φ hφ hpositive hr j k
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he

def closedClass (j k : Fin 4) : Lp (GlobalSobolevGraph.Space rank) 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  (path_memLp_closed G c i hBU u O d φ hφ hpositive hr j k).toLp
    (path G c i hBU u O d φ hφ hpositive hr j k)

theorem closedClass_ae (j k : Fin 4) : closedClass G c i hBU u O d φ hφ hpositive hr j k =ᵐ[
    volume.restrict (Icc (0 : ℝ) T)] path G c i hBU u O d φ hφ hpositive hr j k :=
  MemLp.coeFn_toLp _

theorem norm_closedClass_eq (j k : Fin 4) :
    ‖closedClass G c i hBU u O d φ hφ hpositive hr j k‖=
      ‖spaceTimeClass G c i hBU u O d φ hφ hpositive hr j k‖ := by
  have hμ : volume.restrict (Ioo (0 : ℝ) T)=volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  exact norm_same_time_class _ _ _
    (closedClass_ae G c i hBU u O d φ hφ hpositive hr j k)
    (spaceTimeClass_ae G c i hBU u O d φ hφ hpositive hr j k)
    hμ.symm

theorem value_closedClass_ae (j k : Fin 4) :
    (fun t => GlobalSobolevGraph.value (closedClass G c i hBU u O d φ hφ hpositive hr j k t)) =ᵐ[
      volume.restrict (Icc (0 : ℝ) T)] curvature G c i hBU u O φ j k := by
  have hμ : volume.restrict (Ioo (0 : ℝ) T)=volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      GlobalSobolevGraph.value (path G c i hBU u O d φ hφ hpositive hr j k t)=curvature G c i hBU u O φ j k t := by
    rw [← hμ]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact value_path G c i hBU u O d φ hφ hpositive hr ⟨ht.1,ht.2.le⟩ j k
  filter_upwards [MemLp.coeFn_toLp (path_memLp_closed G c i hBU u O d φ hφ hpositive hr j k),hv] with t ht hv
  exact (congrArg (GlobalSobolevGraph.value (rank := rank)) ht).trans hv

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureH1Local
