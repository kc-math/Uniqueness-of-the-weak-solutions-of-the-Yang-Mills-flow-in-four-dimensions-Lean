import YangMillsUniqueness.Geometry.GeometricBallSmoothEquation
import YangMillsUniqueness.Geometry.MetricBoundedTestApproximation

/-! The actual global geometric PDE admits compact bounded W1,2 Lie
tests on an interior ball in the exact metric-volume weak equation.
Smooth approximations and the passage through the time integral are
constructed; the physical connection is only L2. -/

namespace YangMillsUniqueness.Geometry.GeometricBallBoundedEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r ⊆ (CompactBundleCover.patches i).U)

theorem exists_bounded_test {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hT : 0 ≤ T) (hPDE : DistributionalFlow G c a F T)
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (hw : ∀ j, WeakGradient (ball b r) (q j) (D j)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ∀ᵐ x ∂domainMeasure (ball b r), ‖q j x‖≤C)
    (hl : ∀ j, ∀ᵐ x ∂domainMeasure (ball b r), q j x ∈ G.lie)
    {K : Set Domain} (hK : IsCompact K) (hKB : K ⊆ ball b r)
    (hs : ∀ j, ∀ᵐ x ∂domainMeasure (ball b r), x ∉ K → q j x=0) :
    ∃ χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (ball b r)),
      (χ =ᵐ[domainMeasure (ball b r)] HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 q) ∧
      (∀ᵐ x ∂domainMeasure (ball b r), ‖χ x‖≤2*C) ∧
      ∀ θ : ℝ → ℝ, Model.IsTimeTest T θ →
        IntegrableOn (MetricWeakTestTimeLimit.timeIntegrand (GeometricBallSmoothEquation.patch G c i hBU)
          (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
          (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
          (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t))
          (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 q)
          (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 D) χ θ) (Icc 0 T) ∧
        (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (GeometricBallSmoothEquation.patch G c i hBU)
          (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
          (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
          (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t))
          (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 q)
          (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 D) χ θ t)=0 := by
  let s := GeometricBallSmoothEquation.patch G c i hBU
  obtain ⟨f,Q,Dn,ψ,ψ₀,hf,_,hl',hc,hu,hQ,hψ,hψ₀,hd,_,_,_,hb₀,hLimit⟩ :=
    MetricBoundedTestApproximation.exists_approximation s G q D hw hC hb hl hK hKB hs
  have hAa := GeometricPhysicalBallData.continuousOn_connection G c i hBU ha
  have hFF := GeometricPhysicalBallData.continuousOn_curvature G c i hBU hF
  refine ⟨ψ₀,hψ₀,hb₀,?_⟩
  intro θ hθ
  have hθ₁ : ContDiff ℝ 1 θ := hθ.1.of_le (by simp)
  have ht := hLimit (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
    (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
    (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t)) T hAa hAa hFF θ hθ₁
  have hzero (n : ℕ) : (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t)) (Q n) (Dn n) (ψ n) θ t)=0 :=
    GeometricBallSmoothEquation.smooth_total_equation G c i hBU hT hPDE ha hF
      (f n) (hf n) (hc n) (hu n) (hl' n) (Q n) (Dn n) (ψ n) (hQ n) (hd n) (hψ n) hθ
  have he : (fun n => ∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t)) (Q n) (Dn n) (ψ n) θ t)=
      fun _ : ℕ => (0 : ℝ) := funext hzero
  rw [he] at ht
  exact ⟨MetricWeakTestTimeLimit.timeIntegrand_integrable s hAa hAa hFF _ _ ψ₀ hθ₁,
    tendsto_nhds_unique ht tendsto_const_nhds⟩

theorem bounded_test_equation {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hT : 0 ≤ T) (hPDE : DistributionalFlow G c a F T)
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (hw : ∀ j, WeakGradient (ball b r) (q j) (D j)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ∀ᵐ x ∂domainMeasure (ball b r), ‖q j x‖≤C)
    (hl : ∀ j, ∀ᵐ x ∂domainMeasure (ball b r), q j x ∈ G.lie)
    {K : Set Domain} (hK : IsCompact K) (hKB : K ⊆ ball b r)
    (hs : ∀ j, ∀ᵐ x ∂domainMeasure (ball b r), x ∉ K → q j x=0)
    (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (ball b r)))
    (hχ : χ =ᵐ[domainMeasure (ball b r)] HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 q)
    (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    IntegrableOn (MetricWeakTestTimeLimit.timeIntegrand (GeometricBallSmoothEquation.patch G c i hBU)
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t))
      (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 q)
      (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 D) χ θ) (Icc 0 T) ∧
    (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (GeometricBallSmoothEquation.patch G c i hBU)
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t))
      (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 q)
      (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 D) χ θ t)=0 := by
  obtain ⟨χ',hχ',_,he⟩ := exists_bounded_test G c i hBU hT hPDE ha hF q D hw hC hb hl hK hKB hs
  have hval : χ'=χ := Lp.ext (hχ'.trans hχ.symm)
  subst χ'
  exact he θ hθ

end
end YangMillsUniqueness.Geometry.GeometricBallBoundedEquation
