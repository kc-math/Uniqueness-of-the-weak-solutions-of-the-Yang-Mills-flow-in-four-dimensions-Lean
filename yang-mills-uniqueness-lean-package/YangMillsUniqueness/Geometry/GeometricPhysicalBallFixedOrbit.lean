import YangMillsUniqueness.Gauge.H1OrbitCurvature
import YangMillsUniqueness.Geometry.GeometricPhysicalBallSmoothOrbit
import YangMillsUniqueness.Spatial.SmoothH1ConnectionData
/-! Positive-time representatives retain the same explicitly constructed
inverse proper-group gauge, independent of time. Only the image varies.
This avoids selecting unrelated existential frames when building the
subsequent temporal source. The structural local smooth orbit is explicit. -/

namespace YangMillsUniqueness.Geometry.GeometricPhysicalBallFixedOrbit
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
    ∃ (C : MatrixConnection rank) (hC : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => C x j)),
      (∀ x j, C x j∈G.lie) ∧
      (OpenBallGroupGauge.inverse G hBU S D hw hG).gauged
        (GeometricPhysicalBallPath.connectionPath G c i hBU u t)=SmoothConnectionGauge.valueLp b r C hC := by
  let s := CompactBundleCover.patches i
  have htp : (t : ℝ) ∈ Ioc 0 T := ⟨ht,t.property.2⟩
  let E := CompactPatchSmoothExtension.extend s.compact hV hKV (B t)
  have hE := CompactPatchSmoothExtension.extend_smooth s.compact hV hKV (B t) (hB t htp)
  refine ⟨E,hE,
    CompactPatchSmoothExtension.extend_lie s.compact hV hKV G (B t) (hLie t htp),?_⟩
  rw [GeometricPhysicalBallSmoothOrbit.inverse_image_eq G c i hBU u S D hw hG t]
  apply Lp.ext
  filter_upwards [OpenBallRestriction.map_ae hBU 2
      (MetricRoughGaugeLocalEquation.localConnection G c i S D hG ((setting G c).coefficient (u.connection t))),
    OpenBallRestriction.transfer_ae hBU (hImage t htp),SmoothConnectionGauge.valueLp_ae b r E hE,
    self_mem_ae_restrict measurableSet_ball] with x hr hi he hx
  rw [hr,hi,he]
  apply PiLp.ext
  intro j
  exact (CompactPatchSmoothExtension.extend_eq s.compact hV hKV (B t) (s.patch_compact (hBU hx)) j).symm


include hw in
/-- Genuine H1 arrays for the image of the same fixed physical gauge. -/
theorem positive_h1_image (hr : 0<r)
    {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
    (B : ℝ → MatrixConnection rank)
    (hB : ∀ t∈Ioc 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) V)
    (hLie : ∀ t∈Ioc 0 T, ∀ x∈V, ∀ j, B t x j∈G.lie)
    (hImage : ∀ t∈Ioc 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (B t))
    (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ∃ (q : WeakNormalBallTrace.Values (rank := rank) b r)
      (E : WeakNormalBallTrace.Gradients (rank := rank) b r)
      (hq : ∀ j, WeakGradient (ball b r) (q j) (E j)),
      (∀ᵐ x ∂domainMeasure (ball b r), ∀ j, q j x∈G.lie) ∧
      (OpenBallGroupGauge.inverse G hBU S D hw hG).gauged
        (GeometricPhysicalBallPath.connectionPath G c i hBU u t)=WeakConnectionSobolev.valueTwo q ∧
      WeakConnectionSobolev.curvature b hr q E hq=
        TensorCurvatureTransfer.conjugate (OpenBallGroupGauge.inverse G hBU S D hw hG).value.val
          (GeometricPhysicalBallPath.curvaturePath G c i hBU u t)
          (OpenBallGroupGauge.inverse G hBU S D hw hG).orthogonal := by
  obtain ⟨C,hC,hCLie,hact⟩ := positive_representative G c i hBU u S D hw hG hV hKV B hB hLie hImage t ht
  let q := SmoothH1ConnectionData.values (r := r) b C (fun j => (hC j).of_le (by simp))
  let E := SmoothH1ConnectionData.gradient (r := r) b C (fun j => (hC j).of_le (by simp))
  have hq := SmoothH1ConnectionData.weak_gradient (r := r) b C (fun j => (hC j).of_le (by simp))
  have hqLie : ∀ᵐ x ∂domainMeasure (ball b r), ∀ j, q j x∈G.lie := by
    filter_upwards [ae_all_iff.mpr (fun j => SmoothH1ConnectionData.values_ae (r := r) b C
      (fun k => (hC k).of_le (by simp)) j)] with x hx
    intro j
    rw [show q j x=C x j from hx j]
    exact hCLie x j
  have hactH1 : (OpenBallGroupGauge.inverse G hBU S D hw hG).gauged
      (GeometricPhysicalBallPath.connectionPath G c i hBU u t)=WeakConnectionSobolev.valueTwo q :=
    hact.trans (SmoothH1ConnectionData.valueTwo_eq (r := r) b C hC).symm
  refine ⟨q,E,hq,hqLie,hactH1,?_⟩
  exact (H1OrbitCurvature.curvature_of_h1_image hr (OpenBallGroupGauge.inverse G hBU S D hw hG)
    _ _ (GeometricPhysicalBallPath.weak_curvature G c i hBU u t) q E hq hactH1).symm

end
end YangMillsUniqueness.Geometry.GeometricPhysicalBallFixedOrbit
