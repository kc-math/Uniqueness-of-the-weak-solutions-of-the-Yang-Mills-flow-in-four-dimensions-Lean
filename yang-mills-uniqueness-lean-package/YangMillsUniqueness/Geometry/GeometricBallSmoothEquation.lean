import YangMillsUniqueness.Geometry.GeometricPhysicalBallData
import YangMillsUniqueness.Geometry.GeometricSmoothLocalEquation
import YangMillsUniqueness.Geometry.BoundedMetricTestRestriction
import YangMillsUniqueness.Geometry.MetricStationaryReference
import YangMillsUniqueness.Spatial.CompactSmoothOneFormLp

/-! The global geometric distributional PDE supplies the exact metric
weak equation on every interior coordinate ball. The physical classes
are the constructed restrictions. Metric/density contractions and the
stationary reference term are retained; no ballwise PDE is assumed. -/

namespace YangMillsUniqueness.Geometry.GeometricBallSmoothEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open MetricPatchWeakPairing MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r ⊆ (CompactBundleCover.patches i).U)

def patch : IntrinsicMetricPatch.Patch (CompactBundleCover.centers i) :=
  MetricPatchSubdomain.patch (CompactBundleCover.patches i) isOpen_ball hBU

theorem smooth_deviation_equation {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T)
    (f : Domain → CoefficientFiber rank) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball b r) (hl : ∀ x j, f x j ∈ G.lie)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (D : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (ball b r)))
    (hQ : Q =ᵐ[domainMeasure (ball b r)] f)
    (hD : D =ᵐ[domainMeasure (ball b r)] fun x => WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2
      (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1))))
    (hP : P =ᵐ[domainMeasure (ball b r)] f) {θ : ℝ → ℝ} (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (patch G c i hBU)
      (fun t => GeometricPhysicalBallData.coefficient G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t)) Q D P θ t)=0 := by
  let s := CompactBundleCover.patches i
  let Qs := CompactSmoothOneFormLp.value (domainMeasure s.U) f hf hc 2
  let Ds := CompactSmoothOneFormLp.derivative (domainMeasure s.U) f hf hc
  let Ps := CompactSmoothOneFormLp.value (domainMeasure s.U) f hf hc ∞
  have hQs := CompactSmoothOneFormLp.value_ae (domainMeasure s.U) f hf hc 2
  have hDs := CompactSmoothOneFormLp.derivative_ae (domainMeasure s.U) f hf hc
  have hPs := CompactSmoothOneFormLp.value_ae (domainMeasure s.U) f hf hc ∞
  have hQR : MetricPatchSubdomain.mapLp s isOpen_ball hBU 2 Qs=Q := by
    apply Lp.ext
    filter_upwards [MetricPatchSubdomain.mapLp_ae s isOpen_ball hBU 2 Qs,
      hQs.filter_mono (ae_mono (Measure.restrict_mono hBU le_rfl)),hQ] with x hm hp ht
    exact hm.trans (hp.trans ht.symm)
  have hDR : MetricPatchSubdomain.mapLp s isOpen_ball hBU 2 Ds=D := by
    apply Lp.ext
    filter_upwards [MetricPatchSubdomain.mapLp_ae s isOpen_ball hBU 2 Ds,
      hDs.filter_mono (ae_mono (Measure.restrict_mono hBU le_rfl)),hD] with x hm hp ht
    exact hm.trans (hp.trans ht.symm)
  have hPR : MetricPatchSubdomain.mapLp s isOpen_ball hBU ∞ Ps=P := by
    apply Lp.ext
    filter_upwards [MetricPatchSubdomain.mapLp_ae s isOpen_ball hBU ∞ Ps,
      hPs.filter_mono (ae_mono (Measure.restrict_mono hBU le_rfl)),hP] with x hm hp ht
    exact hm.trans (hp.trans ht.symm)
  have hp (t : ℝ) : MetricWeakTestTimeLimit.timeIntegrand (patch G c i hBU)
      (fun t => GeometricPhysicalBallData.coefficient G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t)) Q D P θ t=
      MetricWeakTestTimeLimit.timeIntegrand s
        (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
        (fun t => GeometricLocalConnection.connection G c i (a t))
        (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t)) Qs Ds Ps θ t := by
    have h1 := MetricPairingRestriction.onePair_restrict s isOpen_ball hBU
      (CocycleIntrinsicL2Space.localValue G c i (a t)) Qs
      (CompactSmoothOneFormLp.value_support (domainMeasure s.U) f hf hc 2 hs)
    have h2 := BoundedMetricTestRestriction.curvaturePair_restrict s isOpen_ball hBU
      (CocycleIntrinsicTwoFormL2Space.localValue G c i (F t)) Ds
      (GeometricLocalConnection.connection G c i (a t)) Ps
      (CompactSmoothOneFormLp.derivative_support (domainMeasure s.U) f hf hc hs)
      (CompactSmoothOneFormLp.value_support (domainMeasure s.U) f hf hc ∞ hs)
    rw [hQR] at h1
    rw [hDR,hPR] at h2
    change onePair (patch G c i hBU) (GeometricPhysicalBallData.coefficient G c i hBU (a t)) Q=_ at h1
    change curvaturePair (patch G c i hBU) (GeometricPhysicalBallData.curvature G c i hBU (F t)) D
      (OpenBallRestriction.map hBU 2 (GeometricLocalConnection.connection G c i (a t))) P=_ at h2
    unfold MetricWeakTestTimeLimit.timeIntegrand
    dsimp only
    rw [GeometricPhysicalBallData.connection_eq_restrict]
    rw [h1,h2]
  calc
    _ = ∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s
        (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
        (fun t => GeometricLocalConnection.connection G c i (a t))
        (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t)) Qs Ds Ps θ t :=
      integral_congr_ae (Eventually.of_forall hp)
    _ = 0 := GeometricSmoothLocalEquation.smooth_local_equation G c hPDE i f hf hc (hs.trans hBU) hl
      Qs Ds Ps hQs hDs hPs θ hθ

theorem smooth_total_equation {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hT : 0 ≤ T) (hPDE : DistributionalFlow G c a F T)
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (f : Domain → CoefficientFiber rank) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball b r) (hl : ∀ x j, f x j ∈ G.lie)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (D : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (ball b r)))
    (hQ : Q =ᵐ[domainMeasure (ball b r)] f)
    (hD : D =ᵐ[domainMeasure (ball b r)] fun x => WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2
      (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1))))
    (hP : P =ᵐ[domainMeasure (ball b r)] f) {θ : ℝ → ℝ} (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (patch G c i hBU)
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.connection G c i hBU (a t))
      (fun t => GeometricPhysicalBallData.curvature G c i hBU (F t)) Q D P θ t)=0 := by
  have he := MetricStationaryReference.integral_add_reference (patch G c i hBU) hT
    ((GeometricPhysicalBallData.coefficient G c i hBU).continuous.comp_continuousOn ha)
    (GeometricPhysicalBallData.continuousOn_connection G c i hBU ha)
    (GeometricPhysicalBallData.continuousOn_curvature G c i hBU hF) Q D P
    (GeometricPhysicalBallData.reference G c i hBU) hθ
  exact he.trans (smooth_deviation_equation G c i hBU hPDE f hf hc hs hl Q D P hQ hD hP hθ)

end
end YangMillsUniqueness.Geometry.GeometricBallSmoothEquation
