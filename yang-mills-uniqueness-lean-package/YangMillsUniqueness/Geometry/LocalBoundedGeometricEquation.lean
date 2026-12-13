import YangMillsUniqueness.Geometry.GeometricSmoothLocalEquation
import YangMillsUniqueness.Geometry.MetricBoundedTestApproximation

/-! The actual global geometric weak equation extends to compactly
supported bounded W1,2 Lie one-form tests in every coordinate patch.
The approximation, genuine smooth bundle tests, weighted time limit and
integrability are proved. No local PDE, physical spatial H1 or W1,4 rough
gauge regularity is supplied as an additional assumption. -/

namespace YangMillsUniqueness.Geometry.LocalBoundedGeometricEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

theorem exists_bounded_test {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T)
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T)) (i : Index G c)
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hw : ∀ j, WeakGradient (CompactBundleCover.patches i).U (q j) (D j)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, ‖q j x‖ ≤ C)
    (hl : ∀ j, ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, q j x ∈ G.lie)
    {K : Set Domain} (hK : IsCompact K) (hKU : K ⊆ (CompactBundleCover.patches i).U)
    (hs : ∀ j, ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, x ∉ K → q j x = 0) :
    ∃ χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (CompactBundleCover.patches i).U),
      (χ =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 q) ∧
      (∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, ‖χ x‖ ≤ 2*C) ∧
      ∀ (θ : ℝ → ℝ), Model.IsTimeTest T θ →
        IntegrableOn (MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
          (fun t => GeometricLocalConnection.connection G c i (a t))
          (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t))
          (HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 q)
          (HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 D) χ θ) (Icc 0 T) ∧
        (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
          (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
          (fun t => GeometricLocalConnection.connection G c i (a t))
          (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t))
          (HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 q)
          (HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 D) χ θ t) = 0 := by
  obtain ⟨f,Q,Dn,ψ,ψ₀,hf,_,hl',hc,hu,hQ,hψ,hψ₀,hd,_,_,_,hb₀,hLimit⟩ :=
    MetricBoundedTestApproximation.exists_approximation (CompactBundleCover.patches i) G q D hw hC hb hl hK hKU hs
  have hba : ContinuousOn (fun t => CocycleIntrinsicL2Space.localValue G c i (a t)) (Icc 0 T) :=
    (CocycleIntrinsicL2Space.localValue G c i).continuous.comp_continuousOn ha
  have hAa := GeometricLocalConnection.continuousOn_connection G c i ha
  have hFF : ContinuousOn (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t)) (Icc 0 T) :=
    (CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn hF
  refine ⟨ψ₀,hψ₀,hb₀,?_⟩
  intro θ hθ
  have hθ₁ : ContDiff ℝ 1 θ := hθ.1.of_le (by simp)
  have ht := hLimit (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
    (fun t => GeometricLocalConnection.connection G c i (a t))
    (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t)) T hba hAa hFF θ hθ₁
  have hzero (n : ℕ) : (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
      (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
      (fun t => GeometricLocalConnection.connection G c i (a t))
      (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t)) (Q n) (Dn n) (ψ n) θ t) = 0 :=
    GeometricSmoothLocalEquation.smooth_local_equation G c hPDE i (f n) (hf n) (hc n) (hu n) (hl' n)
      (Q n) (Dn n) (ψ n) (hQ n) (hd n) (hψ n) θ hθ
  have heq : (fun n => ∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
      (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
      (fun t => GeometricLocalConnection.connection G c i (a t))
      (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t)) (Q n) (Dn n) (ψ n) θ t) =
      fun _ : ℕ => (0 : ℝ) := funext hzero
  rw [heq] at ht
  exact ⟨MetricWeakTestTimeLimit.timeIntegrand_integrable (CompactBundleCover.patches i) hba hAa hFF _ _ ψ₀ hθ₁,
    tendsto_nhds_unique ht tendsto_const_nhds⟩

theorem bounded_test_equation {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T)
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T)) (i : Index G c)
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hw : ∀ j, WeakGradient (CompactBundleCover.patches i).U (q j) (D j)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, ‖q j x‖ ≤ C)
    (hl : ∀ j, ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, q j x ∈ G.lie)
    {K : Set Domain} (hK : IsCompact K) (hKU : K ⊆ (CompactBundleCover.patches i).U)
    (hs : ∀ j, ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, x ∉ K → q j x = 0)
    (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (CompactBundleCover.patches i).U))
    (hχ : χ =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 q)
    (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    IntegrableOn (MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
      (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
      (fun t => GeometricLocalConnection.connection G c i (a t))
      (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t))
      (HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 q)
      (HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 D) χ θ) (Icc 0 T) ∧
    (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
      (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
      (fun t => GeometricLocalConnection.connection G c i (a t))
      (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t))
      (HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 q)
      (HilbertArrayLp.assemble (domainMeasure (CompactBundleCover.patches i).U) 2 D) χ θ t) = 0 := by
  obtain ⟨χ',hχ',_,hp⟩ := exists_bounded_test G c hPDE ha hF i q D hw hC hb hl hK hKU hs
  have he : χ' = χ := Lp.ext (hχ'.trans hχ.symm)
  subst χ'
  exact hp θ hθ

end
end YangMillsUniqueness.Geometry.LocalBoundedGeometricEquation
