import YangMillsUniqueness.Geometry.RoughFrameGeometricRealization

/-! The actual geometric local weak equation and its curvature
identification in a fixed rough frame with a smooth positive-time
representative. Smoothness is required only inside (0,T); the actual
continuous L2 curves, including their initial values, are retained.
Constructing the full Struwe source and its temporal assembly is separate. -/

namespace YangMillsUniqueness.Geometry.MetricSmoothOrbitLocalEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

theorem exists_smooth_source_equation (A : ℝ → Connection G c) {T : ℝ} (hT : 0 ≤ T)
    (hPDE : DistributionalFlow G c (fun t => CocycleFiniteCurvatureHilbert.coefficient G c (A t))
      (fun t => CocycleFiniteCurvatureHilbert.curvature G c (A t)) T)
    (ha : ContinuousOn (fun t => CocycleFiniteCurvatureHilbert.coefficient G c (A t)) (Icc 0 T))
    (hF : ContinuousOn (fun t => CocycleFiniteCurvatureHilbert.curvature G c (A t)) (Icc 0 T))
    (i : Index G c)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hw : WeakGradient (CompactBundleCover.patches i).U S D)
    (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
    (B : ℝ → MatrixConnection rank)
    (hB : ∀ t ∈ Ioo 0 T, ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B t x j))
    (hImage : ∀ (t : ℝ) (ht : t ∈ Ioo 0 T), MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      (CocycleFiniteCurvatureHilbert.coefficient G c (A t)) =
      CompactOpenSmoothConnection.value (CompactBundleCover.patches i).open_patch
        (RoughFrameGeometricRealization.compact_closure (CompactBundleCover.patches i)) (B t) (hB t ht))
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
      (∀ (t : ℝ) (ht : t ∈ Ioo 0 T),
        MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (A t)) =
          CompactOpenSmoothConnection.curvature (CompactBundleCover.patches i).open_patch
            (RoughFrameGeometricRealization.compact_closure (CompactBundleCover.patches i)) (B t) (hB t ht) ∧
        WeakCurvature (CompactBundleCover.patches i).U
          (MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (A t)))
          (MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (A t)))) ∧
      ∀ θ : ℝ → ℝ, Model.IsTimeTest T θ →
        IntegrableOn (MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (A t)))
          (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (A t)))
          (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (A t)))
          Q L P θ) (Icc 0 T) ∧
        (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (A t)))
          (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleFiniteCurvatureHilbert.coefficient G c (A t)))
          (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c (A t)))
          Q L P θ t) = 0 := by
  obtain ⟨Q,L,P,hQ,hP,hL,he⟩ := MetricRoughGaugeLocalEquation.exists_local_equation G c i S D hG
    hT hPDE ha hF hw f hf hc hs hl
  refine ⟨Q,L,P,hQ,hP,hL,?_,he⟩
  intro t ht
  have hcurv := RoughFrameGeometricRealization.local_curvature_of_smooth_image
    G c i S D hG (A t) hw (B t) (hB t ht) (hImage t ht)
  refine ⟨hcurv,?_⟩
  rw [hImage t ht,hcurv]
  exact CompactOpenSmoothConnection.weakCurvature (CompactBundleCover.patches i).open_patch
    (RoughFrameGeometricRealization.compact_closure (CompactBundleCover.patches i)) (B t) (hB t ht)

end
end YangMillsUniqueness.Geometry.MetricSmoothOrbitLocalEquation
