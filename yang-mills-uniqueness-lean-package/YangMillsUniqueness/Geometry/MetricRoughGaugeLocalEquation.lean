import YangMillsUniqueness.Geometry.MetricRoughGaugeFlowRecovery
import YangMillsUniqueness.Gauge.OpenGaugeConnectionPreimage

/-! The global geometric distributional equation yields the actual
weighted local equation in every fixed W1,2 proper-group frame. The new
coefficient and curvature curves are constructed by the inverse affine
action and conjugation. No gauge identities or separate local PDE are
assumed. Curvature identification and global frame compatibility remain
separate geometric obligations. -/

namespace YangMillsUniqueness.Geometry.MetricRoughGaugeLocalEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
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
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)

def localConnection (a : Coefficient G c) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  OpenGaugeConnectionPreimage.connection S D (hG.mono fun x hx => G.orthogonal (S x) hx)
    (GeometricLocalConnection.connection G c i a)

def localCurvature (F : Curvature G c) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  FixedOrthogonalConjugationInverse.tensor S (hG.mono fun x hx => G.orthogonal (S x) hx)
    (CocycleIntrinsicTwoFormL2Space.localValue G c i F)

theorem exists_local_equation {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hT : 0 ≤ T) (hPDE : DistributionalFlow G c a F T)
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hw : WeakGradient (CompactBundleCover.patches i).U S D)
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
      ∀ θ : ℝ → ℝ, Model.IsTimeTest T θ →
        IntegrableOn (MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          (fun t => localConnection G c i S D hG (a t))
          (fun t => localConnection G c i S D hG (a t))
          (fun t => localCurvature G c i S hG (F t)) Q L P θ) (Icc 0 T) ∧
        (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          (fun t => localConnection G c i S D hG (a t))
          (fun t => localConnection G c i S D hG (a t))
          (fun t => localCurvature G c i S hG (F t)) Q L P θ t) = 0 := by
  let hS : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x*MatrixFiber.transpose (S x)=1 :=
    hG.mono fun x hx => G.orthogonal (S x) hx
  have hB : ContinuousOn (fun t => localConnection G c i S D hG (a t)) (Icc 0 T) :=
    (OpenGaugeConnectionPreimage.continuous_connection S D hS).comp_continuousOn
      (GeometricLocalConnection.continuousOn_connection G c i ha)
  have hH : ContinuousOn (fun t => localCurvature G c i S hG (F t)) (Icc 0 T) :=
    (FixedOrthogonalConjugationInverse.continuous_tensor S hS).comp_continuousOn
      ((CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn hF)
  apply MetricRoughGaugeFlowRecovery.exists_source_equation G c hT hPDE ha hF i S D hw hG
    (fun t => localConnection G c i S D hG (a t))
    (fun t => localCurvature G c i S hG (F t)) hB hH
    (fun t _ => (OpenGaugeConnectionPreimage.transformed_connection S D hS
      (GeometricLocalConnection.connection G c i (a t))).symm)
    (fun t _ => (FixedOrthogonalConjugationInverse.tensor_cancel S hS
      (CocycleIntrinsicTwoFormL2Space.localValue G c i (F t))).symm) f hf hc hs hl

end
end YangMillsUniqueness.Geometry.MetricRoughGaugeLocalEquation
