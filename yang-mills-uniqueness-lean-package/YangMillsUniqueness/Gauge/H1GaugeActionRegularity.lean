import YangMillsUniqueness.Gauge.SobolevGroupGauge
import YangMillsUniqueness.Gauge.H1GaugeRegularity
import YangMillsUniqueness.Gauge.SobolevCurvatureCovariance
import YangMillsUniqueness.Spatial.WeakCurvatureUniqueness

/-! The actual Sobolev gauge action identity derives the first-order
law and W2,2 regularity of that same proper-group gauge between genuine
H1 connections. Curvature conjugacy identifies any already constructed
distributional curvature of the target. No gauge Hessian is assumed. -/

namespace YangMillsUniqueness.Gauge.H1GaugeActionRegularity
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakExterior
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}

theorem firstOrder_of_action (W : SobolevGroupGauge.Data G c r)
    (A a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (ha : W.gauged A=a) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      W.derivative x i=W.value.val x*a x i-A x i*W.value.val x := by
  filter_upwards [W.gauged_ae A,W.orthogonal] with x hg ho
  rw [ha] at hg
  intro i
  have he := congrArg (fun V => W.value.val x*V) (hg i)
  have hl : W.value.val x*a x i=W.derivative x i+A x i*W.value.val x := by
    simpa only [mul_add,← mul_assoc,ho,one_mul] using he
  exact eq_sub_iff_add_eq.mpr hl.symm

theorem exists_secondWeakGradient_of_action (hr : 0<r)
    (q v : Values (rank := rank) c r) (D E : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hv : ∀ i, WeakGradient (ball c r) (v i) (E i))
    (W : SobolevGroupGauge.Data G c r)
    (ha : W.gauged (WeakConnectionSobolev.valueTwo q)=WeakConnectionSobolev.valueTwo v) :
    ∃ (F : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
      (H : Gradients (rank := rank) c r),
      F =ᵐ[domainMeasure (ball c r)] W.derivative ∧
      ‖F‖≤‖WeakConnectionSobolev.valueFour c hr v E hv‖+‖WeakConnectionSobolev.valueFour c hr q D hq‖ ∧
      (∀ i, WeakGradient (ball c r) (fun x => W.derivative x i) (H i)) ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i j,
        H i x j=(W.derivative x j*v i x+W.value.val x*E i x j)-
          (D i x j*W.value.val x+q i x*W.derivative x j)) ∧
      ‖HilbertCurvature.gradientTensor H‖≤
        2*(‖HilbertCurvature.gradientTensor E‖+‖HilbertCurvature.gradientTensor D‖)+
        4*(‖WeakConnectionSobolev.valueFour c hr v E hv‖+‖WeakConnectionSobolev.valueFour c hr q D hq‖)^2 := by
  have hg : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      W.derivative x i=W.value.val x*v i x-q i x*W.value.val x := by
    filter_upwards [firstOrder_of_action W _ _ ha,WeakConnectionSobolev.valueTwo_ae q,
      WeakConnectionSobolev.valueTwo_ae v] with x he hq hv
    intro i
    have hi := he i
    rw [hq,hv] at hi
    exact hi
  exact H1GaugeRegularity.exists_secondWeakGradient hr q v D E hq hv
    W.value.val W.derivative W.weak_gradient W.orthogonal hg

theorem curvature_eq_of_action (hr : 0<r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (W : SobolevGroupGauge.Data G c r)
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (ha : W.gauged (WeakConnectionSobolev.valueTwo q)=a)
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : WeakCurvature (ball c r) a F) :
    F=TensorCurvatureTransfer.conjugate W.value.val
      (WeakConnectionSobolev.curvature c hr q D hq) W.orthogonal := by
  have hc := SobolevConnectionGauge.weakCurvature_gauged hr q D hq
    W.value.val W.derivative W.weak_gradient W.orthogonal
  change WeakCurvature (ball c r) (W.gauged (WeakConnectionSobolev.valueTwo q)) _ at hc
  rw [ha] at hc
  exact weakCurvature_unique a F _ hF hc

theorem norm_curvature_of_action (hr : 0<r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (W : SobolevGroupGauge.Data G c r)
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (ha : W.gauged (WeakConnectionSobolev.valueTwo q)=a)
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : WeakCurvature (ball c r) a F) :
    ‖F‖=‖WeakConnectionSobolev.curvature c hr q D hq‖ := by
  rw [curvature_eq_of_action hr q D hq W a ha F hF]
  exact TensorCurvatureTransfer.norm_conjugate _ _ _

end
end YangMillsUniqueness.Gauge.H1GaugeActionRegularity
