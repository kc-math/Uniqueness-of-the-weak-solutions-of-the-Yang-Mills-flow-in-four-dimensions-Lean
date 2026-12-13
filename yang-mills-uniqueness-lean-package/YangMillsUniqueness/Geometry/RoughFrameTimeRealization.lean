import YangMillsUniqueness.Geometry.MetricRoughGaugeLocalEquation
import YangMillsUniqueness.Geometry.MetricRoughGaugeDissipation

/-! The actual intrinsic bundle weak time derivative supplies the local
inverse-frame derivative, interval L2 velocity, initial value and metric
dissipation. All maps are constructed from the bundle and fixed gauge;
no independent local temporal source data are supplied. -/

namespace YangMillsUniqueness.Geometry.RoughFrameTimeRealization
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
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

def linear : Coefficient G c →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  (FixedRoughGaugeTimeTransport.linear S (hG.mono fun x hx => G.orthogonal (S x) hx)).comp
    (CocycleIntrinsicL2Space.localValue G c i)

omit [T2Space M] in
theorem norm_linear (v : Coefficient G c) :
    ‖linear G c i S hG v‖=‖CocycleIntrinsicL2Space.localValue G c i v‖ :=
  FixedRoughGaugeTimeTransport.norm_linear S (hG.mono fun x hx => G.orthogonal (S x) hx) _

omit [T2Space M] in
theorem norm_linear_le (v : Coefficient G c) :
    ‖linear G c i S hG v‖≤(Real.sqrt (CocycleIntrinsicL2Space.data G c).lower)⁻¹*‖v‖ := by
  rw [norm_linear]
  exact CocycleIntrinsicL2Space.norm_localValue_le G c i v

theorem continuousOn_localConnection {a : ℝ → Coefficient G c} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (a t)) (Icc 0 T) :=
  FixedRoughGaugeTimeTransport.continuousOn_path S D (hG.mono fun x hx => G.orthogonal (S x) hx)
    ((CocycleIntrinsicL2Space.localValue G c i).continuous.comp_continuousOn ha)
    (BundleFiniteCurvatureConnection.referenceLp G (CocycleCanonicalFrames.frameData G c) i)

theorem weakTimeDerivative {a v : ℝ → Coefficient G c} {T : ℝ}
    (hT : 0 ≤ T) (ha : ContinuousOn a (Icc 0 T)) (hw : Model.HasWeakTimeDerivative a v T) :
    Model.HasWeakTimeDerivative
      (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG (a t))
      (fun t => linear G c i S hG (v t)) T :=
  FixedRoughGaugeTimeTransport.weakTimeDerivative S D (hG.mono fun x hx => G.orthogonal (S x) hx) hT
    ((CocycleIntrinsicL2Space.localValue G c i).continuous.comp_continuousOn ha)
    (WeakTimeDerivativeMap.map (CocycleIntrinsicL2Space.localValue G c i) hw)
    (BundleFiniteCurvatureConnection.referenceLp G (CocycleCanonicalFrames.frameData G c) i)

omit [T2Space M] in
theorem velocity_memLp {v : ℝ → Coefficient G c} {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => linear G c i S hG (v t)) 2 (volume.restrict (Icc 0 T)) :=
  hv.continuousLinearMap_comp (linear G c i S hG)

def velocity {v : ℝ → Coefficient G c} {T : ℝ} (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U)) 2
      (volume.restrict (Icc 0 T)) := WeakTimeDerivativeMap.velocity (linear G c i S hG) hv

omit [T2Space M] in
theorem velocity_ae {v : ℝ → Coefficient G c} {T : ℝ} (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    velocity G c i S hG hv =ᵐ[volume.restrict (Icc 0 T)] fun t => linear G c i S hG (v t) :=
  WeakTimeDerivativeMap.velocity_ae (linear G c i S hG) hv

omit [T2Space M] in
theorem norm_velocity_le {v : ℝ → Coefficient G c} {T : ℝ} (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    ‖velocity G c i S hG hv‖≤(Real.sqrt (CocycleIntrinsicL2Space.data G c).lower)⁻¹*‖hv.toLp v‖ := by
  have hL : ‖linear G c i S hG‖≤(Real.sqrt (CocycleIntrinsicL2Space.data G c).lower)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_linear_le G c i S hG)
  exact (WeakTimeDerivativeMap.norm_velocity_le (linear G c i S hG) hv).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

theorem initial_value {a : ℝ → Coefficient G c} {a₀ : Coefficient G c} (h₀ : a 0=a₀) :
    MetricRoughGaugeLocalEquation.localConnection G c i S D hG (a 0)=
      MetricRoughGaugeLocalEquation.localConnection G c i S D hG a₀ := congrArg _ h₀

omit [T2Space M] in
theorem weighted_dissipation_eq {v : ℝ → Coefficient G c} {T : ℝ} (η : ℝ → ℝ) :
    (∫ t in Icc 0 T, MetricPatchWeakPairing.onePair (CompactBundleCover.patches i)
      (linear G c i S hG (v t)) (linear G c i S hG (v t))*η t)=
      ∫ t in Icc 0 T, MetricPatchWeakPairing.onePair (CompactBundleCover.patches i)
        (CocycleIntrinsicL2Space.localValue G c i (v t)) (CocycleIntrinsicL2Space.localValue G c i (v t))*η t :=
  MetricRoughGaugeDissipation.weighted_dissipation_eq (CompactBundleCover.patches i) S
    (hG.mono fun x hx => G.orthogonal (S x) hx) η

end
end YangMillsUniqueness.Geometry.RoughFrameTimeRealization
