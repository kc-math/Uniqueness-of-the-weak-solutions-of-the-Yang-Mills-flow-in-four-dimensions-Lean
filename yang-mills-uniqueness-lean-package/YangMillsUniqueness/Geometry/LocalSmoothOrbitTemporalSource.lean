import YangMillsUniqueness.Geometry.TemporalSolutionRoughFrameData
import YangMillsUniqueness.Geometry.CompactRoughFrameSmoothImage
import YangMillsUniqueness.Geometry.MetricLocalVelocityEquation

/-! Construct concrete local source data from an actual geometric weak
solution and its fixed locally smooth positive-time rough image. The
global coordinate extension, local weak PDE, actual curvature, temporal
derivative, velocity and initial value are all proved. The fixed orbit
remains structural input; global source assembly and comparison are open. -/

namespace YangMillsUniqueness.Geometry.LocalSmoothOrbitTemporalSource
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

theorem exists_local_source {T : ℝ} {z : Initial G c}
    (u : Model.StruweTemporalSolution (setting G c) z T) (hT : 0 ≤ T) (i : Index G c)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hw : WeakGradient (CompactBundleCover.patches i).U S D)
    (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
    {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
    (B : ℝ → MatrixConnection rank)
    (hB : ∀ t ∈ Ioo 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) V)
    (hLie : ∀ t ∈ Ioo 0 T, ∀ x ∈ V, ∀ j, B t x j ∈ G.lie)
    (hImage : ∀ t ∈ Ioo 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (B t))
    (f : Domain → CoefficientFiber rank) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (CompactBundleCover.patches i).U)
    (hl : ∀ x j, f x j ∈ G.lie) :
    ∃ (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
      (L : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
      (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (CompactBundleCover.patches i).U)),
      (Q =ᵐ[domainMeasure (CompactBundleCover.patches i).U] f) ∧
      (P =ᵐ[domainMeasure (CompactBundleCover.patches i).U] f) ∧
      (L =ᵐ[domainMeasure (CompactBundleCover.patches i).U] fun x => WithLp.toLp 2 (fun j : Fin 4 =>
        WithLp.toLp 2 (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1)))) ∧
      ContinuousOn (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG
        (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t))) (Icc 0 T) ∧
      MemLp (fun t => RoughFrameTimeRealization.linear G c i S hG (u.velocity t)) 2 (volume.restrict (Icc 0 T)) ∧
      Model.HasWeakTimeDerivative
        (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
        (fun t => RoughFrameTimeRealization.linear G c i S hG (u.velocity t)) T ∧
      MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection 0))=
        MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleIntrinsicL2Space.h1Coefficient G c z) ∧
      (∀ t ∈ Ioo 0 T,
        (MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)) =ᵐ[
          domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.curvatureField (B t)) ∧
        WeakCurvature (CompactBundleCover.patches i).U
          (MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
          (MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))) ∧
      ∀ θ : ℝ → ℝ, Model.IsTimeTest T θ →
        IntegrableOn (MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
          (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
          (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
          Q L P θ) (Icc 0 T) ∧
        (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
          (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
          (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
          Q L P θ t) = 0 := by
  obtain ⟨E,hE,hELie,hEimage,hCurvEq⟩ := CompactRoughFrameSmoothImage.exists_extended_image
    G c i S D hG u.connection hV hKV B hB hLie hImage
  obtain ⟨Q,L,P,hQ,hP,hL,hCurv,hEq⟩ := MetricSmoothOrbitLocalEquation.exists_smooth_source_equation
    G c u.connection hT (GeometricTemporalRealization.solution_distributional_flow G c u)
    u.connection_continuous u.curvature_continuous i S D hw hG E hE hEimage f hf hc hs hl
  have htime := TemporalSolutionRoughFrameData.time_data G c i S D hG u hT
  refine ⟨Q,L,P,hQ,hP,hL,htime.1,htime.2.1,htime.2.2,
    TemporalSolutionRoughFrameData.initial_value G c i S D hG u,?_,hEq⟩
  intro t ht
  exact ⟨CompactRoughFrameSmoothImage.local_curvature_ae G c i S D hG (u.connection t) hw hV hKV
    (B t) (hB t ht) (hImage t ht),(hCurv t ht).2⟩


theorem exists_ae_velocity_source {T : ℝ} {z : Initial G c}
    (u : Model.StruweTemporalSolution (setting G c) z T) (hT : 0 ≤ T) (i : Index G c)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hw : WeakGradient (CompactBundleCover.patches i).U S D)
    (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
    {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
    (B : ℝ → MatrixConnection rank)
    (hB : ∀ t ∈ Ioo 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) V)
    (hLie : ∀ t ∈ Ioo 0 T, ∀ x ∈ V, ∀ j, B t x j ∈ G.lie)
    (hImage : ∀ t ∈ Ioo 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (B t))
    (f : Domain → CoefficientFiber rank) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (CompactBundleCover.patches i).U)
    (hl : ∀ x j, f x j ∈ G.lie) :
    ∃ (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
      (L : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
      (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (CompactBundleCover.patches i).U)),
      (Q =ᵐ[domainMeasure (CompactBundleCover.patches i).U] f) ∧
      (P =ᵐ[domainMeasure (CompactBundleCover.patches i).U] f) ∧
      (L =ᵐ[domainMeasure (CompactBundleCover.patches i).U] fun x => WithLp.toLp 2 (fun j : Fin 4 =>
        WithLp.toLp 2 (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1)))) ∧
      (∀ t ∈ Ioo 0 T,
        (MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)) =ᵐ[
          domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.curvatureField (B t)) ∧
        WeakCurvature (CompactBundleCover.patches i).U
          (MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
          (MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T →
        MetricPatchWeakPairing.onePair (CompactBundleCover.patches i)
          (RoughFrameTimeRealization.linear G c i S hG (u.velocity t)) Q+
        MetricPatchCovariantPairing.curvaturePair (CompactBundleCover.patches i)
          (MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t))) L
          (MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t))) P=0 := by
  obtain ⟨Q,L,P,hQ,hP,hL,hCont,hv,hTime,hInit,hCurv,hEq⟩ := exists_local_source
    G c u hT i S D hw hG hV hKV B hB hLie hImage f hf hc hs hl
  have hFc : ContinuousOn (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG
      (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t))) (Icc 0 T) :=
    (FixedOrthogonalConjugationInverse.continuous_tensor S (hG.mono fun x hx => G.orthogonal (S x) hx)).comp_continuousOn
      ((CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn u.curvature_continuous)
  refine ⟨Q,L,P,hQ,hP,hL,hCurv,?_⟩
  exact MetricLocalVelocityEquation.ae_velocity_equation (CompactBundleCover.patches i)
    hCont hCont hFc hv hTime Q L P (fun θ hθ => (hEq θ hθ).2)

end
end YangMillsUniqueness.Geometry.LocalSmoothOrbitTemporalSource
