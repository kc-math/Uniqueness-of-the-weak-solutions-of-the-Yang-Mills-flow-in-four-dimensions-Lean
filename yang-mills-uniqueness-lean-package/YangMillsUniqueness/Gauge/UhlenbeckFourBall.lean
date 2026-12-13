import YangMillsUniqueness.Gauge.UniformSmoothCoulombBall

/-!
# Critical four-dimensional gauge fixing with radius-uniform thresholds

The positive curvature and connection thresholds depend on matrix rank
alone, not on the ball center, radius or closed orthogonal subgroup.
Actual proper-Lie H1 approximation and compactness construct the gauge
for H1 sources. The same gauge has L4 first and L2 second weak derivatives.
All normal tests and the actual curvature covariance are retained.
-/

namespace YangMillsUniqueness.Gauge.UhlenbeckFourBall
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace CoulombBallSobolev
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (G : ClosedMatrixGroup rank) (c : Domain) {r : ℝ} (hr : 0<r)

theorem admits
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hLie : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, q i x ∈ G.lie)
    (hF : ‖WeakConnectionSobolev.curvature c hr q D hw‖<UniformSmoothCoulombBall.epsilon rank) :
    SmallGaugeBranch.Admits G c r (UniformSmoothCoulombBall.rho rank)
      (WeakConnectionSobolev.valueTwo q) (WeakConnectionSobolev.curvature c hr q D hw) :=
  SmallGaugeDensity.admits_of_smooth hr (UniformSmoothCoulombBall.absorption rank)
    (UniformSmoothCoulombBall.smoothExistence G c hr) q D hw hLie hF

theorem exists_gauge
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hLie : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, q i x ∈ G.lie)
    (hF : ‖WeakConnectionSobolev.curvature c hr q D hw‖<UniformSmoothCoulombBall.epsilon rank) :
    ∃ (P : DiscreteRelativeGenerator.Node G c r)
      (E4 : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
      (H : Gradients (rank := rank) c r),
      P.physical=WeakConnectionSobolev.valueTwo q ∧
      ‖P.connection.four‖≤UniformSmoothCoulombBall.rho rank ∧
      P.connection.curvature=TensorCurvatureTransfer.conjugate P.gauge.val
        (WeakConnectionSobolev.curvature c hr q D hw) P.orthogonal.property ∧
      ‖P.connection.tensor‖≤2*‖WeakConnectionSobolev.curvature c hr q D hw‖ ∧
      ‖P.connection.two‖≤16*r*‖WeakConnectionSobolev.curvature c hr q D hw‖ ∧
      ‖P.connection.four‖≤2*criticalConstant*‖WeakConnectionSobolev.curvature c hr q D hw‖ ∧
      E4 =ᵐ[domainMeasure (ball c r)] P.derivative ∧
      (∀ i, WeakGradient (ball c r) (fun x => P.derivative x i) (H i)) ∧
      ‖E4‖≤2*criticalConstant*‖WeakConnectionSobolev.curvature c hr q D hw‖+
        ‖WeakConnectionSobolev.valueFour c hr q D hw‖ := by
  obtain ⟨P,hphysical,hsmall,hcov,hgrad,hvalue,hfour⟩ :=
    SmallGaugeBranch.exists_with_curvature_bounds hr (UniformSmoothCoulombBall.absorption rank)
      (admits G c hr q D hw hLie hF)
  obtain ⟨E4,H,hE,hH,hEbound⟩ := CoulombNodeH2Gauge.exists_secondWeakGradient hr P q D hw hphysical
  exact ⟨P,E4,H,hphysical,hsmall,hcov,hgrad,hvalue,hfour,hE,hH,
    hEbound.trans (add_le_add_left hfour _)⟩

end
end YangMillsUniqueness.Gauge.UhlenbeckFourBall
