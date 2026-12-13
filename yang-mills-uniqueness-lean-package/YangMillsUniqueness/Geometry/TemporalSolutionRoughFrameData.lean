import YangMillsUniqueness.Geometry.RoughFrameTimeRealization
import YangMillsUniqueness.Geometry.GeometricTemporalRealization

/-! Actual local temporal data extracted from a weak solution in the
constructed geometric setting. The inverse frame, reference connection,
velocity and transformed initial value are all identified. The interface
alone does not assert a positive-time smooth orbit or uniqueness. -/

namespace YangMillsUniqueness.Geometry.TemporalSolutionRoughFrameData
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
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
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)

theorem time_data (hT : 0 ≤ T) :
    ContinuousOn (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      ((setting G c).coefficient (u.connection t))) (Icc 0 T) ∧
    MemLp (fun t => RoughFrameTimeRealization.linear G c i S hG (u.velocity t)) 2 (volume.restrict (Icc 0 T)) ∧
    Model.HasWeakTimeDerivative
      (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG ((setting G c).coefficient (u.connection t)))
      (fun t => RoughFrameTimeRealization.linear G c i S hG (u.velocity t)) T :=
  ⟨RoughFrameTimeRealization.continuousOn_localConnection G c i S D hG u.connection_continuous,
    RoughFrameTimeRealization.velocity_memLp G c i S hG u.velocity_square_integrable,
    RoughFrameTimeRealization.weakTimeDerivative G c i S D hG hT u.connection_continuous u.weak_time_derivative⟩

theorem initial_value :
    MetricRoughGaugeLocalEquation.localConnection G c i S D hG ((setting G c).coefficient (u.connection 0))=
      MetricRoughGaugeLocalEquation.localConnection G c i S D hG (CocycleIntrinsicL2Space.h1Coefficient G c z) := by
  have h₀ := congrArg (setting G c).coefficient u.initial_value
  have he := h₀.trans (CocycleWeakFlowSetting.initial_coefficient G c z)
  exact congrArg (MetricRoughGaugeLocalEquation.localConnection G c i S D hG) he

theorem velocity_bound :
    ‖RoughFrameTimeRealization.velocity G c i S hG u.velocity_square_integrable‖≤
      (Real.sqrt (CocycleIntrinsicL2Space.data G c).lower)⁻¹*‖u.velocity_square_integrable.toLp u.velocity‖ :=
  RoughFrameTimeRealization.norm_velocity_le G c i S hG u.velocity_square_integrable

theorem weighted_dissipation_eq (η : ℝ → ℝ) :
    (∫ t in Icc 0 T, MetricPatchWeakPairing.onePair (CompactBundleCover.patches i)
      (RoughFrameTimeRealization.linear G c i S hG (u.velocity t))
      (RoughFrameTimeRealization.linear G c i S hG (u.velocity t))*η t)=
      ∫ t in Icc 0 T, MetricPatchWeakPairing.onePair (CompactBundleCover.patches i)
        (CocycleIntrinsicL2Space.localValue G c i (u.velocity t))
        (CocycleIntrinsicL2Space.localValue G c i (u.velocity t))*η t :=
  RoughFrameTimeRealization.weighted_dissipation_eq G c i S hG η

end
end YangMillsUniqueness.Geometry.TemporalSolutionRoughFrameData
