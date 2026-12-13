import YangMillsUniqueness.Gauge.SmoothSmallCoulombExistence
import YangMillsUniqueness.Gauge.CoulombNodeH2Gauge

/-!
# Actual small-curvature gauge fixing for H1 data on a fixed four-ball

The smooth existence theorem is proved, so the existing Lie-preserving
critical density and compactness argument constructs actual small normal
Coulomb nodes for every H1 source below the displayed positive threshold.
The same gauge has actual L4 first and L2 second weak derivatives. The
threshold still depends on the fixed ball radius and matrix rank; no
radius-uniform transport, curved realization or flow uniqueness is claimed.
-/

namespace YangMillsUniqueness.Gauge.SmallCurvatureCoulombBall
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace CoulombBallSobolev
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)

theorem absorption_threshold :
    8*criticalConstant*SmoothSmallCoulombExistence.rho (rank := rank) hr≤1 :=
  (CoulombChartSmallness.bounds_of_norm_le rank hr le_rfl 0
    (by simpa only [norm_zero,SmoothSmallCoulombExistence.rho] using
      (SmoothSmallCoulombExistence.rho_pos (rank := rank) hr).le)).2.2

theorem admits
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (hLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, q i x ∈ G.lie)
    (hF : ‖WeakConnectionSobolev.curvature 0 hr q D hw‖<SmoothSmallCoulombExistence.epsilon (rank := rank) hr) :
    SmallGaugeBranch.Admits G (0 : Domain) r (SmoothSmallCoulombExistence.rho (rank := rank) hr)
      (WeakConnectionSobolev.valueTwo q) (WeakConnectionSobolev.curvature 0 hr q D hw) :=
  SmallGaugeDensity.admits_of_smooth hr (absorption_threshold (rank := rank) hr)
    (SmoothSmallCoulombExistence.smoothExistence G hr) q D hw hLie hF

theorem exists_gauge
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (hLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, q i x ∈ G.lie)
    (hF : ‖WeakConnectionSobolev.curvature 0 hr q D hw‖<SmoothSmallCoulombExistence.epsilon (rank := rank) hr) :
    ∃ (P : DiscreteRelativeGenerator.Node G (0 : Domain) r)
      (E4 : Lp (CoefficientFiber rank) 4 (domainMeasure (ball (0 : Domain) r)))
      (H : Gradients (rank := rank) (0 : Domain) r),
      P.physical=WeakConnectionSobolev.valueTwo q ∧
      ‖P.connection.four‖≤SmoothSmallCoulombExistence.rho (rank := rank) hr ∧
      P.connection.curvature=TensorCurvatureTransfer.conjugate P.gauge.val
        (WeakConnectionSobolev.curvature 0 hr q D hw) P.orthogonal.property ∧
      ‖P.connection.tensor‖≤2*‖WeakConnectionSobolev.curvature 0 hr q D hw‖ ∧
      ‖P.connection.two‖≤16*r*‖WeakConnectionSobolev.curvature 0 hr q D hw‖ ∧
      ‖P.connection.four‖≤2*criticalConstant*‖WeakConnectionSobolev.curvature 0 hr q D hw‖ ∧
      E4 =ᵐ[domainMeasure (ball (0 : Domain) r)] P.derivative ∧
      (∀ i, WeakGradient (ball (0 : Domain) r) (fun x => P.derivative x i) (H i)) ∧
      ‖E4‖≤2*criticalConstant*‖WeakConnectionSobolev.curvature 0 hr q D hw‖+
        ‖WeakConnectionSobolev.valueFour 0 hr q D hw‖ := by
  obtain ⟨P,hphysical,hsmall,hcov,hgrad,hvalue,hfour⟩ :=
    SmallGaugeBranch.exists_with_curvature_bounds hr (absorption_threshold (rank := rank) hr)
      (admits G hr q D hw hLie hF)
  obtain ⟨E4,H,hE,hH,hEbound⟩ := CoulombNodeH2Gauge.exists_secondWeakGradient hr P q D hw hphysical
  exact ⟨P,E4,H,hphysical,hsmall,hcov,hgrad,hvalue,hfour,hE,hH,
    hEbound.trans (add_le_add_left hfour _)⟩

end
end YangMillsUniqueness.Gauge.SmallCurvatureCoulombBall
