import YangMillsUniqueness.Gauge.UhlenbeckFourBall
import YangMillsUniqueness.Gauge.WeakOrbitAdmitsTransfer

/-!
# Actual small Coulomb nodes for rough smooth-gauge-orbit connections

The physical connection is only L2 with its actual L2 weak curvature.
An actual proper-group W1,2 gauge to a smooth Lie-valued representative
identifies the same curvature and its norm. The proved uniform ball gauge
theorem and actual weak-gauge composition then construct a small H1/L4
Coulomb node for the original physical connection. No physical H1
regularity or target-node premise is introduced.
-/

namespace YangMillsUniqueness.Gauge.SmallCoulombSmoothOrbit
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment SobolevGroupGauge CoulombBallSobolev
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}

theorem admits (hr : 0<r) (R : Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : WeakExterior.WeakCurvature (ball c r) A F)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (hLie : ∀ x i, B x i ∈ G.lie) (himage : R.gauged A=SmoothConnectionGauge.valueLp c r B hB)
    (hsmall : ‖F‖<UniformSmoothCoulombBall.epsilon rank) :
    SmallGaugeBranch.Admits G c r (UniformSmoothCoulombBall.rho rank) A F := by
  have hcov := WeakOrbitAdmitsTransfer.curvature_of_smooth_image hr R A F hF B hB himage
  have hnorm : ‖SmoothConnectionGauge.curvatureLp c r B hB‖=‖F‖ := by
    rw [← hcov,TensorCurvatureTransfer.norm_conjugate]
  have hBsmall : ‖SmoothConnectionGauge.curvatureLp c r B hB‖<UniformSmoothCoulombBall.epsilon rank := by
    rw [hnorm]
    exact hsmall
  have hb := UniformSmoothCoulombBall.admits G c hr B hB hLie hBsmall
  have hnode : SmallGaugeBranch.Admits G c r (UniformSmoothCoulombBall.rho rank) (R.gauged A)
      (TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal) := by
    rw [himage,hcov]
    exact hb
  exact WeakOrbitAdmitsTransfer.transfer hr R A F hnode

theorem exists_node (hr : 0<r) (R : Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : WeakExterior.WeakCurvature (ball c r) A F)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (hLie : ∀ x i, B x i ∈ G.lie) (himage : R.gauged A=SmoothConnectionGauge.valueLp c r B hB)
    (hsmall : ‖F‖<UniformSmoothCoulombBall.epsilon rank) :
    ∃ P : DiscreteRelativeGenerator.Node G c r,
      P.physical=A ∧ ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank ∧
      P.connection.curvature=TensorCurvatureTransfer.conjugate P.gauge.val F P.orthogonal.property ∧
      ‖P.connection.tensor‖≤2*‖F‖ ∧ ‖P.connection.two‖≤16*r*‖F‖ ∧
      ‖P.connection.four‖≤2*criticalConstant*‖F‖ :=
  SmallGaugeBranch.exists_with_curvature_bounds hr (UniformSmoothCoulombBall.absorption rank)
    (admits hr R A F hF B hB hLie himage hsmall)

end
end YangMillsUniqueness.Gauge.SmallCoulombSmoothOrbit
