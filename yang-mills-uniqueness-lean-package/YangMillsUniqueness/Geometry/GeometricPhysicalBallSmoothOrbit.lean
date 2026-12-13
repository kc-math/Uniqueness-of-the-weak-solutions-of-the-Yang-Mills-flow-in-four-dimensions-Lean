import YangMillsUniqueness.Geometry.GeometricPhysicalBallPath
import YangMillsUniqueness.Gauge.OpenBallGroupGauge
import YangMillsUniqueness.Spatial.CompactPatchSmoothExtension
import YangMillsUniqueness.Analysis.StaticIntervalCoulombSources

/-! A fixed local rough/smooth orbit of the geometric flow produces
the actual smooth-gauge source condition on every interior ball. The
same restricted inverse gauge is used at every positive time. Spatial
extensions are constructed from the compact patch, including at the
chosen positive upper endpoint before the first singular time. -/

namespace YangMillsUniqueness.Geometry.GeometricPhysicalBallSmoothOrbit
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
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
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r ⊆ (CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)

theorem inverse_image_eq (t : Icc (0 : ℝ) T) :
    (OpenBallGroupGauge.inverse G hBU S D hw hG).gauged (GeometricPhysicalBallPath.connectionPath G c i hBU u t)=
      OpenBallRestriction.map hBU 2 (MetricRoughGaugeLocalEquation.localConnection G c i S D hG
        ((setting G c).coefficient (u.connection t))) := by
  change (OpenBallGroupGauge.inverse G hBU S D hw hG).gauged
    (GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection t)))=_
  rw [GeometricPhysicalBallData.connection_eq_restrict]
  exact OpenBallGroupGauge.inverse_gauged_restrict G hBU S D hw hG (CompactBundleCover.patches i).open_patch _

include hw in
theorem positive_representative
    {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
    (B : ℝ → MatrixConnection rank)
    (hB : ∀ t ∈ Ioc 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) V)
    (hLie : ∀ t ∈ Ioc 0 T, ∀ x ∈ V, ∀ j, B t x j ∈ G.lie)
    (hImage : ∀ t ∈ Ioc 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (B t))
    (t : Icc (0 : ℝ) T) (ht : 0 < (t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
      (GeometricPhysicalBallPath.connectionPath G c i hBU u t) := by
  let s := CompactBundleCover.patches i
  have htp : (t : ℝ) ∈ Ioc 0 T := ⟨ht,t.property.2⟩
  let E := CompactPatchSmoothExtension.extend s.compact hV hKV (B t)
  have hE := CompactPatchSmoothExtension.extend_smooth s.compact hV hKV (B t) (hB t htp)
  refine ⟨OpenBallGroupGauge.inverse G hBU S D hw hG,E,hE,
    CompactPatchSmoothExtension.extend_lie s.compact hV hKV G (B t) (hLie t htp),?_⟩
  rw [inverse_image_eq G c i hBU u S D hw hG t]
  apply Lp.ext
  filter_upwards [OpenBallRestriction.map_ae hBU 2
      (MetricRoughGaugeLocalEquation.localConnection G c i S D hG ((setting G c).coefficient (u.connection t))),
    OpenBallRestriction.transfer_ae hBU (hImage t htp),SmoothConnectionGauge.valueLp_ae b r E hE,
    self_mem_ae_restrict measurableSet_ball] with x hr hi he hx
  rw [hr,hi,he]
  apply PiLp.ext
  intro j
  exact (CompactPatchSmoothExtension.extend_eq s.compact hV hKV (B t) (s.patch_compact (hBU hx)) j).symm

end
end YangMillsUniqueness.Geometry.GeometricPhysicalBallSmoothOrbit
