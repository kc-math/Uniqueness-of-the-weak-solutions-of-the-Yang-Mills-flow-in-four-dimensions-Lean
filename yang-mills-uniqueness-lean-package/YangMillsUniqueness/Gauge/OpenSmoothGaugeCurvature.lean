import YangMillsUniqueness.Gauge.WeakCurvatureCovariance
import YangMillsUniqueness.Gauge.OpenGaugeTestCovariance
import YangMillsUniqueness.Spatial.WeakCurlOpenLocalization
import YangMillsUniqueness.Spatial.WeakCurvatureLimit

/-! Actual distributional curvature covariance for smooth connections
through W1,2 orthogonal gauges on arbitrary open domains. Ball proofs
patch through literal compact-test equations. The L2 version identifies
the same actual source value and curvature representatives. -/

namespace YangMillsUniqueness.Gauge.OpenSmoothGaugeCurvature
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakExterior
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

def rawConnection (B : MatrixConnection rank) (S : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun i : Fin 4 => MatrixFiber.transpose (S x)*D x i+MatrixFiber.transpose (S x)*B x i*S x)

def rawCurvature (B : MatrixConnection rank) (S : Domain → MatrixFiber rank)
    (x : Domain) : HilbertCurvature.TensorFiber rank :=
  TensorCurvatureTransfer.action (S x) (SmoothConnectionGauge.curvatureField B x)

theorem weakCurvature_smooth (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i)) :
    WeakCurvature U (SmoothConnectionGauge.valueField B) (SmoothConnectionGauge.curvatureField B) := by
  have hD (i : Fin 4) : WeakGradient U (fun x => SmoothConnectionGauge.valueField B x i)
      (BallPoincare.coordinateGradient (fun x => B x i)) :=
    SmoothWeakGradient.weakGradient_coordinateGradient ((hB i).of_le (by simp)) U
  apply (weakCurl_of_component_gradients (SmoothConnectionGauge.valueField B)
    (fun i => BallPoincare.coordinateGradient (fun x => B x i)) hD).congr (EventuallyEq.rfl)
  apply Eventually.of_forall
  intro x
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  simp only [PiLp.toLp_apply,PiLp.sub_apply,SmoothWeakGradient.coordinateGradient_apply,
    SmoothConnectionGauge.curvatureField,CoordinateCurvature.curvature,
    CoordinateCurvature.derivativeArray,EuclideanSpace.basisFun_apply,HilbertCurvature.bracketFiber,
    SmoothConnectionGauge.valueField]
  abel

theorem weakCurvature_raw (hU : IsOpen U)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1) :
    WeakCurvature U (rawConnection B S D) (rawCurvature B S) := by
  apply WeakCurlOpenLocalization.curvature_of_open_neighborhoods
  intro x hx
  obtain ⟨r,hr,hBU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,?_⟩
  have hμ : domainMeasure (ball x r) ≤ domainMeasure U := Measure.restrict_mono hBU le_rfl
  have hq := (Lp.memLp S).mono_measure hμ
  have hd := (Lp.memLp D).mono_measure hμ
  let Sv := hq.toLp S
  let Dv := hd.toLp D
  have hwv : WeakGradient (ball x r) Sv Dv :=
    SmoothWeakGradient.weakGradient_congr (WeakGradientOpenLocalization.restrict hw hBU)
      hq.coeFn_toLp.symm hd.coeFn_toLp.symm
  have hSv : ∀ᵐ y ∂domainMeasure (ball x r), Sv y*MatrixFiber.transpose (Sv y)=1 := by
    filter_upwards [hq.coeFn_toLp,hS.filter_mono (ae_mono hμ)] with y he ho
    change Sv y=S y at he
    rwa [he]
  apply (SmoothConnectionGauge.weakCurvature_gauged hr B hB Sv Dv hwv hSv).congr
  · filter_upwards [SmoothConnectionGauge.gauged_ae B hB Sv Dv hSv,
      hq.coeFn_toLp,hd.coeFn_toLp] with y hg hs hd
    change Sv y=S y at hs
    change Dv y=D y at hd
    apply PiLp.ext
    intro i
    simpa only [rawConnection,PiLp.toLp_apply,hs,hd] using hg i
  · filter_upwards [SmoothConnectionGauge.gaugedCurvature_ae B hB Sv hSv,hq.coeFn_toLp] with y hf hs
    change Sv y=S y at hs
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    simpa only [rawCurvature,TensorCurvatureTransfer.action_apply,
      SmoothConnectionGauge.curvatureField,PiLp.toLp_apply,hs] using hf i j

theorem weakCurvature_gauged (hU : IsOpen U)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U))
    (hA : A =ᵐ[domainMeasure U] SmoothConnectionGauge.valueField B)
    (hF : F =ᵐ[domainMeasure U] SmoothConnectionGauge.curvatureField B)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1) :
    WeakCurvature U (OpenGaugeTestCovariance.transformedConnection S D hS A)
      (TensorCurvatureTransfer.conjugate S F hS) := by
  apply (weakCurvature_raw hU B hB S D hw hS).congr
  · filter_upwards [OpenGaugeTestCovariance.transformedConnection_ae S D hS A,hA] with x hg ha
    apply PiLp.ext
    intro i
    rw [hg i,ha]
    rfl
  · filter_upwards [TensorCurvatureTransfer.conjugate_ae S F hS,hF] with x hg hf
    rw [hg,hf]
    rfl

end
end YangMillsUniqueness.Gauge.OpenSmoothGaugeCurvature
