import YangMillsUniqueness.Spatial.SmoothWeakBianchi
import YangMillsUniqueness.Spatial.WeakConnectionSobolev
import YangMillsUniqueness.Spatial.WeakCurvatureUniqueness

/-! The actual curvature of every genuine weak H1 connection satisfies
the distributional Bianchi identity. The existing constructed smooth
graph approximation converges in critical L4 and curvature L2. Its
smooth Bianchi identities pass to the limit in the bounded scalar-test
forms. No weak Bianchi or curvature approximation contract is assumed. -/

namespace YangMillsUniqueness.Spatial.H1WeakBianchi
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature WeakConnectionSobolev
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) {r : ℝ} (hr : 0<r)
  (q : Values (rank := rank) b r) (D : Gradients (rank := rank) b r)
  (hw : ∀ i,WeakGradient (ball b r) (q i) (D i))
  (S : SmoothApproximation b hr q D hw)
local notation "μ" => domainMeasure (ball b r)

def approximantCurvature (n : ℕ) : Lp (TensorFiber rank) 2 μ :=
  HilbertCurvature.curvature (S.four n) (S.gradient n)

theorem approximantCurvature_ae (n : ℕ) : approximantCurvature b hr q D hw S n
    =ᵐ[μ] SmoothWeakBianchi.curvature (S.field n) := by
  filter_upwards [HilbertCurvature.curvature_ae_coordinate (S.field n) (S.four n) (S.gradient n)
    (S.four_ae n) (S.gradient_ae n)] with x hx
  exact PiLp.ext (fun i => PiLp.ext (fun j => hx i j))

theorem approximant_bianchi (n : ℕ) : WeakBianchi.Holds (ball b r) (S.two n)
    (approximantCurvature b hr q D hw S n) :=
  (SmoothWeakBianchi.holds (S.field n) (S.smooth n) (ball b r)).congr
    (S.two_ae n).symm (approximantCurvature_ae b hr q D hw S n).symm

theorem approximantCurvature_tendsto : Tendsto (approximantCurvature b hr q D hw S) atTop
    (𝓝 (WeakConnectionSobolev.curvature b hr q D hw)) :=
  WeakConnectionSobolev.tendsto_curvature S.four_tendsto S.gradient_tendsto

theorem holds : WeakBianchi.Holds (ball b r) (WeakConnectionSobolev.valueTwo q)
    (WeakConnectionSobolev.curvature b hr q D hw) := by
  obtain ⟨S⟩ := WeakConnectionSobolev.nonempty_smoothApproximation b hr q D hw
  exact WeakBianchi.of_tendsto
    (Eventually.of_forall (approximant_bianchi b hr q D hw S)) S.two_tendsto
    (approximantCurvature_tendsto b hr q D hw S)

include hr D hw in
theorem of_weak_curvature (a : Lp (CoefficientFiber rank) 2 μ) (F : Lp (TensorFiber rank) 2 μ)
    (ha : a =ᵐ[μ] coefficientField q) (hF : WeakExterior.WeakCurvature (ball b r) a F) :
    WeakBianchi.Holds (ball b r) a F := by
  have he : a=WeakConnectionSobolev.valueTwo q :=
    Lp.ext (ha.trans (WeakConnectionSobolev.valueTwo_ae q).symm)
  rw [he] at hF ⊢
  have hcurv := WeakExterior.weakCurvature_unique _ _ _ hF (WeakConnectionSobolev.weakCurvature b hr q D hw)
  rw [hcurv]
  exact holds b hr q D hw

end
end YangMillsUniqueness.Spatial.H1WeakBianchi
