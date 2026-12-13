import YangMillsUniqueness.Spatial.SubspaceConnectionApproximation
import YangMillsUniqueness.Spatial.SmallGaugeBranch
import YangMillsUniqueness.Gauge.SmoothConnectionGaugeData

/-!
# Reduction of H1 small-gauge existence to the smooth case

The critical approximation is constructed with coefficients in the same
actual Lie algebra. Its nonlinear curvatures converge strongly in L2.
The proved static closedness theorem then passes small gauge existence
from smooth connections to H1 sources below the same strict threshold.
Smooth small-gauge existence is an explicit input here and remains open
in the project; this module does not assert Uhlenbeck's full theorem.
-/

namespace YangMillsUniqueness.Spatial.SmallGaugeDensity

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakConnectionSobolev CoulombBallSobolev
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r ρ ε : ℝ} {G : ClosedMatrixGroup rank}
local notation "μₓ" => domainMeasure (ball c r)

def SmoothExistence (G : ClosedMatrixGroup rank) (c : Domain) (r ρ ε : ℝ) : Prop :=
  ∀ (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)),
    (∀ x i, A x i ∈ G.lie) → ‖Gauge.SmoothConnectionGauge.curvatureLp c r A hA‖ < ε →
      SmallGaugeBranch.Admits G c r ρ (Gauge.SmoothConnectionGauge.valueLp c r A hA)
        (Gauge.SmoothConnectionGauge.curvatureLp c r A hA)

/-- The input is the smooth static existence theorem alone; there is no
assumption of an H1 target gauge, convergent gauge sequence or target
Coulomb representative. Projection and compactness construct them. -/
theorem admits_of_smooth (hr : 0 < r) (hρ : 8*criticalConstant*ρ ≤ 1)
    (hsmooth : SmoothExistence G c r ρ ε)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hLie : ∀ᵐ x ∂μₓ, ∀ i, q i x ∈ G.lie)
    (hF : ‖WeakConnectionSobolev.curvature c hr q D hw‖ < ε) :
    SmallGaugeBranch.Admits G c r ρ (WeakConnectionSobolev.valueTwo q)
      (WeakConnectionSobolev.curvature c hr q D hw) := by
  obtain ⟨B⟩ := SubspaceConnectionApproximation.nonempty_approximation G.lie hr q D hw hLie
  have htwo (n : ℕ) : B.two n = Gauge.SmoothConnectionGauge.valueLp c r (B.field n) (B.smooth n) :=
    Lp.ext ((B.two_ae n).trans (Gauge.SmoothConnectionGauge.valueLp_ae c r (B.field n) (B.smooth n)).symm)
  have hcurv (n : ℕ) : HilbertCurvature.curvature (B.four n) (B.gradient n) =
      Gauge.SmoothConnectionGauge.curvatureLp c r (B.field n) (B.smooth n) := by
    apply Lp.ext
    filter_upwards [B.curvature_ae n,
      Gauge.SmoothConnectionGauge.curvatureLp_ae c r (B.field n) (B.smooth n)] with x hb hc
    ext i j
    rw [hb i j, hc]
    rfl
  have hsmall : ∀ᶠ n in atTop, ‖HilbertCurvature.curvature (B.four n) (B.gradient n)‖ < ε :=
    B.curvature_tendsto.norm.eventually_lt_const hF
  have hnodes : ∀ᶠ n in atTop, SmallGaugeBranch.Admits G c r ρ (B.two n)
      (HilbertCurvature.curvature (B.four n) (B.gradient n)) := by
    filter_upwards [hsmall] with n hn
    rw [htwo n, hcurv n]
    apply hsmooth (B.field n) (B.smooth n) (B.field_mem n)
    rwa [← hcurv n]
  exact SmallGaugeBranch.admits_of_tendsto hr hρ B.two_tendsto B.curvature_tendsto hnodes

end
end YangMillsUniqueness.Spatial.SmallGaugeDensity
