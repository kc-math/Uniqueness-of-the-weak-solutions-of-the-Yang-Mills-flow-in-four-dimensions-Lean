import YangMillsUniqueness.Geometry.LocalBoundedGeometricEquation
import YangMillsUniqueness.Geometry.MetricFixedGaugeTimeEquation
import YangMillsUniqueness.Gauge.OpenGaugeTestValueIdentification

/-! Recover the actual weighted local flow equation in a fixed rough
frame. The source and physical curves must have the displayed actual
gauge identities. All pulled tests, their derivatives, boundedness and
admission to the physical equation are constructed. No physical spatial
H1 regularity, extra local PDE, or irreducibility is assumed. -/

namespace YangMillsUniqueness.Geometry.MetricRoughGaugeFlowRecovery
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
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

theorem exists_source_equation {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hT : 0 ≤ T) (hPDE : DistributionalFlow G c a F T)
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T)) (i : Index G c)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hw : WeakGradient (CompactBundleCover.patches i).U S D)
    (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
    (B : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (H : ℝ → Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hB : ContinuousOn B (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hA : ∀ t ∈ Icc 0 T, GeometricLocalConnection.connection G c i (a t) =
      OpenGaugeTestCovariance.transformedConnection S D
        (hG.mono fun x hx => G.orthogonal (S x) hx) (B t))
    (hCurv : ∀ t ∈ Icc 0 T, CocycleIntrinsicTwoFormL2Space.localValue G c i (F t) =
      TensorCurvatureTransfer.conjugate S (H t) (hG.mono fun x hx => G.orthogonal (S x) hx))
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
          B B H Q L P θ) (Icc 0 T) ∧
        (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          B B H Q L P θ t) = 0 := by
  let s := CompactBundleCover.patches i
  obtain ⟨C,q,E,χ,P,L,hS,hC,hwq,hb,hLie,hSupp,hq,hE,hχ,hBound,hRaw,hP,hL,hcov,hNorm⟩ :=
    OpenGaugeCovariantTests.exists_data G s.open_patch S D hw hG f hf hc hl
  let Q := FiniteMeasureTop.lower (domainMeasure s.U) 2 P
  have hQ : Q =ᵐ[domainMeasure s.U] f := (FiniteMeasureTop.lower_ae (domainMeasure s.U) 2 P).trans hP
  have hqv := OpenGaugeTestValueIdentification.assembled_eq S hS q χ P f hχ hRaw hP
  let R := BundleFiniteCurvatureConnection.referenceLp G (CocycleCanonicalFrames.frameData G c) i
  let Z := OpenGaugeTestData.logarithmicDerivative S D hS-R
  have hβ (t : ℝ) (ht : t ∈ Icc 0 T) :
      CocycleIntrinsicL2Space.localValue G c i (a t) = Z+FixedOrthogonalConjugation.coefficient S hS (B t) := by
    have he := hA t ht
    change R+CocycleIntrinsicL2Space.localValue G c i (a t) =
      OpenGaugeTestData.logarithmicDerivative S D hS+FixedOrthogonalConjugation.coefficient S hS (B t) at he
    calc
      _ = (R+CocycleIntrinsicL2Space.localValue G c i (a t))-R := by abel
      _ = (OpenGaugeTestData.logarithmicDerivative S D hS+
          FixedOrthogonalConjugation.coefficient S hS (B t))-R := congrArg (fun v => v-R) he
      _ = _ := by dsimp only [Z]; abel
  refine ⟨Q,L,P,hQ,hP,hL,?_⟩
  intro θ hθ
  have hz := LocalBoundedGeometricEquation.bounded_test_equation G c hPDE ha hF i
    q E hwq hC hb hLie hc hs hSupp χ hχ θ hθ
  have heq : (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s
      (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
      (fun t => GeometricLocalConnection.connection G c i (a t))
      (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t))
      (HilbertArrayLp.assemble (domainMeasure s.U) 2 q)
      (HilbertArrayLp.assemble (domainMeasure s.U) 2 E) χ θ t) =
      ∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s
        (fun t => Z+FixedOrthogonalConjugation.coefficient S hS (B t))
        (fun t => OpenGaugeTestCovariance.transformedConnection S D hS (B t))
        (fun t => TensorCurvatureTransfer.conjugate S (H t) hS)
        (FixedOrthogonalConjugation.coefficient S hS Q)
        (HilbertArrayLp.assemble (domainMeasure s.U) 2 E) χ θ t := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    unfold MetricWeakTestTimeLimit.timeIntegrand
    dsimp only
    rw [hβ t ht,hA t ht,hCurv t ht,hqv]
  have ht := MetricFixedGaugeTimeEquation.integral_eq s S D hS Q L
    (HilbertArrayLp.assemble (domainMeasure s.U) 2 E) P χ hcov hT hB hB hH Z hθ
  refine ⟨MetricWeakTestTimeLimit.timeIntegrand_integrable s hB hB hH Q L P
    (hθ.1.of_le (by simp)),?_⟩
  exact (ht.symm.trans heq.symm).trans hz.2

end
end YangMillsUniqueness.Geometry.MetricRoughGaugeFlowRecovery
