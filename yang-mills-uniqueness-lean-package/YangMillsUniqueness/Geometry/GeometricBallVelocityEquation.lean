import YangMillsUniqueness.Geometry.GeometricBallBoundedEquation
import YangMillsUniqueness.Geometry.GeometricPhysicalBallPath
import YangMillsUniqueness.Geometry.MetricLocalVelocityEquation
import YangMillsUniqueness.Geometry.GeometricTemporalRealization
import YangMillsUniqueness.Analysis.WeakTimeDerivativeMap

/-! The velocity equation for each actual physical-ball compact bounded weak Lie test
is derived from the geometric solution's global weak equation and literal
time derivative. The physical connection has only L2 spatial regularity. -/

namespace YangMillsUniqueness.Geometry.GeometricBallVelocityEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open MetricPatchWeakPairing MetricPatchCovariantPairing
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
  (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : Metric.ball b r⊆(CompactBundleCover.patches i).U) {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)

def expression
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (Metric.ball b r)))
    (D : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (Metric.ball b r)))
    (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (Metric.ball b r))) (t : ℝ) : ℝ :=
  onePair (GeometricBallSmoothEquation.patch G c i hBU) (GeometricPhysicalBallPath.velocity G c i hBU u t) Q+
    curvaturePair (GeometricBallSmoothEquation.patch G c i hBU)
      (GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (u.connection t)))
      D (GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection t))) χ

theorem ae_velocity_equation (hT : 0≤T)
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (Metric.ball b r)))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (Metric.ball b r)))
    (hw : ∀ j, WeakGradient (Metric.ball b r) (q j) (D j)) {C : ℝ} (hC : 0≤C)
    (hb : ∀ j, ∀ᵐ x ∂domainMeasure (Metric.ball b r), ‖q j x‖≤C)
    (hl : ∀ j, ∀ᵐ x ∂domainMeasure (Metric.ball b r), q j x∈G.lie)
    {K : Set Domain} (hK : IsCompact K) (hKU : K⊆(Metric.ball b r))
    (hs : ∀ j, ∀ᵐ x ∂domainMeasure (Metric.ball b r), x∉K → q j x=0)
    (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (Metric.ball b r)))
    (hχ : χ =ᵐ[domainMeasure (Metric.ball b r)]
      HilbertArrayLp.assemble (domainMeasure (Metric.ball b r)) 2 q) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t∈Ioo 0 T →
      expression G c i hBU u (HilbertArrayLp.assemble (domainMeasure (Metric.ball b r)) 2 q)
        (HilbertArrayLp.assemble (domainMeasure (Metric.ball b r)) 2 D) χ t=0 := by
  exact MetricLocalVelocityEquation.ae_velocity_equation (GeometricBallSmoothEquation.patch G c i hBU)
    (GeometricPhysicalBallData.continuousOn_connection G c i hBU u.connection_continuous)
    (GeometricPhysicalBallData.continuousOn_connection G c i hBU u.connection_continuous)
    (GeometricPhysicalBallData.continuousOn_curvature G c i hBU u.curvature_continuous)
    (GeometricPhysicalBallPath.velocity_memLp G c i hBU u)
    (GeometricPhysicalBallPath.weakTimeDerivative G c i hBU u hT)
    _ _ χ (fun θ hθ => (GeometricBallBoundedEquation.bounded_test_equation G c i hBU hT
      (GeometricTemporalRealization.solution_distributional_flow G c u)
      u.connection_continuous u.curvature_continuous q D hw hC hb hl hK hKU hs χ hχ θ hθ).2)

end
end YangMillsUniqueness.Geometry.GeometricBallVelocityEquation
