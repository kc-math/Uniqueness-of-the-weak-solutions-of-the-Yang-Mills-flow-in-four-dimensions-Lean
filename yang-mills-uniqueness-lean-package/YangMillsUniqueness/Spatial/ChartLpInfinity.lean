import YangMillsUniqueness.Spatial.NonlinearChartDifferential
import YangMillsUniqueness.Spatial.ThirdSobolevLieLogarithm

/-! Actual L-infinity chart composition and covector pullback. The
composition is a contraction, using the proved null-set transport.
The covector multiplier has the actual compact Jacobian bound. -/

namespace YangMillsUniqueness.Spatial.ChartLpInfinity
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : Window) {μ : Measure Domain}
  (h : w.targetMeasure≤μ)

def compose (q : Lp V ∞ μ) : Lp V ∞ w.sourceMeasure :=
  NonlinearChartLp.pull w ∞ (NonlinearChartRestriction.restrictL h ∞ q)

theorem compose_ae (q : Lp V ∞ μ) :
    compose w h q =ᵐ[w.sourceMeasure] fun y => q (point w.chart y) :=
  (NonlinearChartLp.pull_ae w ∞ (NonlinearChartRestriction.restrictL h ∞ q)).trans
    (w.quasi_forward.ae (NonlinearChartRestriction.restrictL_ae h ∞ q))

theorem norm_compose_le (q : Lp V ∞ μ) : ‖compose w h q‖≤‖q‖ := by
  letI : IsFiniteMeasure w.sourceMeasure := w.source_finite
  have hb : ∀ᵐ y ∂w.sourceMeasure, ‖compose w h q y‖≤‖q‖ := by
    filter_upwards [compose_ae w h q,
      (NonlinearChartRestriction.quasiFrom w h).ae
        (ThirdSobolevLieLogarithm.norm_ae_le_norm_top μ q)] with y he hn
    rw [he]
    exact hn
  simpa only [ENNReal.toReal_top,inv_zero,Real.rpow_zero,one_mul] using
    Lp.norm_le_of_ae_bound (norm_nonneg q) hb

private def linear : Lp V ∞ μ →ₗ[ℝ] Lp V ∞ w.sourceMeasure where
  toFun := compose w h
  map_add' q z := by
    apply Lp.ext
    filter_upwards [compose_ae w h (q+z),compose_ae w h q,compose_ae w h z,
      Lp.coeFn_add (compose w h q) (compose w h z),
      (NonlinearChartRestriction.quasiFrom w h).ae (Lp.coeFn_add q z)] with y hqz hq hz hout hin
    rw [hqz,hout,hin]
    change q (point w.chart y)+z (point w.chart y)=compose w h q y+compose w h z y
    rw [hq,hz]
  map_smul' a q := by
    apply Lp.ext
    filter_upwards [compose_ae w h (a • q),compose_ae w h q,
      Lp.coeFn_smul a (compose w h q),
      (NonlinearChartRestriction.quasiFrom w h).ae (Lp.coeFn_smul a q)] with y haq hq hout hin
    change compose w h (a • q) y=(a • compose w h q) y
    rw [haq,hout,hin]
    change a • q (point w.chart y)=a • compose w h q y
    rw [hq]

def composeL : Lp V ∞ μ →L[ℝ] Lp V ∞ w.sourceMeasure :=
  (linear w h).mkContinuous 1 (fun q => by
    change ‖compose w h q‖ ≤ 1 * ‖q‖
    simpa only [one_mul] using norm_compose_le w h q)

variable {rank : ℕ}

def covectorL : Lp (CoefficientFiber rank) ∞ μ →L[ℝ] Lp (CoefficientFiber rank) ∞ w.sourceMeasure :=
  (NonlinearChartDifferential.multiplyL w ∞).comp (composeL w h)

theorem covector_ae (q : Lp (CoefficientFiber rank) ∞ μ) :
    covectorL w h q =ᵐ[w.sourceMeasure] fun y =>
      NonlinearChartDifferential.action (fderiv ℝ w.chart y) (q (point w.chart y)) := by
  filter_upwards [NonlinearChartDifferential.multiply_ae w ∞ (composeL w h q),compose_ae w h q,
    ae_restrict_mem w.open_patch.measurableSet] with y hm hp hy
  change NonlinearChartDifferential.multiply w ∞ (composeL w h q) y=_
  rw [hm]
  change NonlinearChartDifferential.field rank w y (compose w h q y)=_
  rw [hp,NonlinearChartDifferential.field_eq w (w.patch_source hy)]
  rfl

theorem norm_covector_le (q : Lp (CoefficientFiber rank) ∞ μ) :
    ‖covectorL w h q‖≤NonlinearChartDifferential.bound rank w*‖q‖ :=
  (NonlinearChartDifferential.norm_multiply_le w ∞ (composeL w h q)).trans
    (mul_le_mul_of_nonneg_left (norm_compose_le w h q) (NonlinearChartDifferential.bound_nonneg w))

theorem covector_compatible {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞)
    (q : Lp (CoefficientFiber rank) p μ) (ψ : Lp (CoefficientFiber rank) ∞ μ) (hq : q =ᵐ[μ] ψ) :
    NonlinearChartDifferential.pullL w h p hp q =ᵐ[w.sourceMeasure] covectorL w h ψ := by
  filter_upwards [NonlinearChartDifferential.pullL_ae w h p hp q,covector_ae w h ψ,
    (NonlinearChartRestriction.quasiFrom w h).ae hq] with y hq' hψ he
  rw [hq',hψ,he]

theorem covector_zero_off (q : Lp (CoefficientFiber rank) ∞ μ) {K : Set Domain}
    (hq : ∀ᵐ x ∂μ, x∉K → q x=0) :
    ∀ᵐ y ∂w.sourceMeasure, point w.chart y∉K → covectorL w h q y=0 := by
  filter_upwards [covector_ae w h q,(NonlinearChartRestriction.quasiFrom w h).ae hq] with y he hs
  intro hy
  rw [he,hs hy]
  change NonlinearChartDifferential.actionL (fderiv ℝ w.chart y) 0=0
  exact map_zero _

end
end YangMillsUniqueness.Spatial.ChartLpInfinity
