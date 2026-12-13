import YangMillsUniqueness.Spatial.LocalChartCompactOneForm
import YangMillsUniqueness.Spatial.CompactSmoothOneFormLp
import YangMillsUniqueness.Spatial.C2ChartCovariantTensor

/-! Genuine L2 and bounded classes of the local inverse-chart test,
with its actual L2 derivative tensor. The same classes recover the
original scalar-times-covector test and its full derivative after pullback.
No global coordinate homeomorphism or extension hypothesis is used. -/

namespace YangMillsUniqueness.Spatial.LocalChartCompactTestLp
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
local instance finite_window (w : Window2) : IsFiniteMeasure w.sourceMeasure := w.toWindow.source_finite
variable {rank : ℕ} (w : Window2)
  (hi : ContDiffOn ℝ (⊤ : ℕ∞) w.chart.symm w.chart.target)
  {c : Domain} {r : ℝ} (hw : w.toWindow.image⊆ball c r)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
  (hs : tsupport φ⊆w.U) (v : CoefficientFiber rank)

include hi hφ hc hs in
theorem smooth_component (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => LocalChartCompactOneForm.field w.chart φ v x i) :=
  LocalChartCompactOneForm.smooth_component w.chart hi φ hφ hc (hs.trans w.patch_source) v i

include hc hs in
theorem compact_support : HasCompactSupport (LocalChartCompactOneForm.field w.chart φ v) :=
  LocalChartCompactOneForm.compact_support w.chart φ hc (hs.trans w.patch_source) v

def sourceValue (p : ℝ≥0∞) [Fact (1≤p)] : Lp (CoefficientFiber rank) p (domainMeasure (ball c r)) :=
  CompactSmoothOneFormLp.value (domainMeasure (ball c r)) (LocalChartCompactOneForm.field w.chart φ v)
    (smooth_component w hi φ hφ hc hs v) (compact_support w φ hc hs v) p

def sourceDerivative : Lp (TensorFiber rank) 2 (domainMeasure (ball c r)) :=
  CompactSmoothOneFormLp.derivative (domainMeasure (ball c r)) (LocalChartCompactOneForm.field w.chart φ v)
    (smooth_component w hi φ hφ hc hs v) (compact_support w φ hc hs v)

include hφ in
theorem target_smooth_component (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => (φ x • v) i) := by
  simpa only [PiLp.smul_apply,Pi.smul_def'] using hφ.smul (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Domain => v i))

def targetValue (p : ℝ≥0∞) [Fact (1≤p)] : Lp (CoefficientFiber rank) p w.sourceMeasure :=
  CompactSmoothOneFormLp.value w.sourceMeasure (fun x => φ x • v) (target_smooth_component φ hφ v) hc.smul_right p

def targetDerivative : Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactSmoothOneFormLp.derivative w.sourceMeasure (fun x => φ x • v) (target_smooth_component φ hφ v) hc.smul_right

theorem sourceValue_ae (p : ℝ≥0∞) [Fact (1≤p)] :
    sourceValue w hi (c := c) (r := r) φ hφ hc hs v p =ᵐ[domainMeasure (ball c r)] LocalChartCompactOneForm.field w.chart φ v :=
  CompactSmoothOneFormLp.value_ae _ _ _ _ p

theorem sourceDerivative_ae : sourceDerivative w hi (c := c) (r := r) φ hφ hc hs v =ᵐ[domainMeasure (ball c r)]
    C2ChartCalculus.sourceGradient (fun x i => LocalChartCompactOneForm.field w.chart φ v x i) := by
  filter_upwards [CompactSmoothOneFormLp.derivative_ae (domainMeasure (ball c r))
      (LocalChartCompactOneForm.field w.chart φ v) (smooth_component w hi φ hφ hc hs v) (compact_support w φ hc hs v)] with x hx
  change sourceDerivative w hi (c := c) (r := r) φ hφ hc hs v x=_ at hx
  rw [hx]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  exact (SmoothWeakGradient.coordinateGradient_apply (fun y => LocalChartCompactOneForm.field w.chart φ v y i) x j).symm

theorem targetValue_ae (p : ℝ≥0∞) [Fact (1≤p)] : targetValue w φ hφ hc v p =ᵐ[w.sourceMeasure] fun x => φ x • v :=
  CompactSmoothOneFormLp.value_ae _ _ _ _ p

theorem targetDerivative_ae : targetDerivative w φ hφ hc v =ᵐ[w.sourceMeasure]
    C2ChartCalculus.sourceGradient (fun x i => (φ x • v) i) := by
  filter_upwards [CompactSmoothOneFormLp.derivative_ae w.sourceMeasure (fun x => φ x • v)
    (target_smooth_component φ hφ v) hc.smul_right] with x hx
  change targetDerivative w φ hφ hc v x=_ at hx
  rw [hx]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  exact (SmoothWeakGradient.coordinateGradient_apply (fun y => (φ y • v) i) x j).symm

theorem value_roundtrip (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) :
    C2ChartOneForm.valueL w hw p hp (sourceValue w hi (c := c) (r := r) φ hφ hc hs v p)=targetValue w φ hφ hc v p := by
  apply Lp.ext
  filter_upwards [C2ChartOneForm.valueL_ae w hw p hp (sourceValue w hi (c := c) (r := r) φ hφ hc hs v p),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      (sourceValue_ae w hi (c := c) (r := r) φ hφ hc hs v p),targetValue_ae w φ hφ hc v p,
    ae_restrict_mem w.open_patch.measurableSet] with y ht hQ hq hy
  rw [ht,hQ,hq,NonlinearChartMeasure.point_eq _ (w.patch_source hy)]
  exact LocalChartCompactOneForm.roundtrip w.toWindow φ v (w.patch_source hy)

theorem bounded_roundtrip : C2ChartCovariantTensor.bounded w hw
    (sourceValue w hi (c := c) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))=targetValue w φ hφ hc v (⊤ : ℝ≥0∞) := by
  apply Lp.ext
  filter_upwards [C2ChartCovariantTensor.bounded_ae w hw (sourceValue w hi (c := c) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞)),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      (sourceValue_ae w hi (c := c) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞)),targetValue_ae w φ hφ hc v (⊤ : ℝ≥0∞),
    ae_restrict_mem w.open_patch.measurableSet] with y ht hQ hq hy
  rw [ht,hQ,hq,NonlinearChartMeasure.point_eq _ (w.patch_source hy)]
  exact LocalChartCompactOneForm.roundtrip w.toWindow φ v (w.patch_source hy)

theorem gradient_roundtrip : C2ChartOneForm.gradient w hw
    (sourceValue w hi (c := c) (r := r) φ hφ hc hs v 2)
    (sourceDerivative w hi (c := c) (r := r) φ hφ hc hs v)=targetDerivative w φ hφ hc v := by
  let f : MatrixConnection rank := fun x i => LocalChartCompactOneForm.field w.chart φ v x i
  have hf (i : Fin 4) : ContDiff ℝ 1 (fun x => f x i) :=
    (smooth_component w hi φ hφ hc hs v i).of_le (by simp)
  apply Lp.ext
  filter_upwards [C2ChartOneForm.gradient_ae w hw (sourceValue w hi (c := c) (r := r) φ hφ hc hs v 2)
      (sourceDerivative w hi (c := c) (r := r) φ hφ hc hs v),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      (sourceValue_ae w hi (c := c) (r := r) φ hφ hc hs v 2),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      (sourceDerivative_ae w hi (c := c) (r := r) φ hφ hc hs v),targetDerivative_ae w φ hφ hc v,
    ae_restrict_mem w.open_patch.measurableSet] with y ht hQ hD hq hy
  rw [ht,hQ,hD,hq,NonlinearChartMeasure.point_eq _ (w.patch_source hy)]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  have he : (fun z => C2ChartCalculus.oneForm w f z i) =ᶠ[𝓝 y] fun z => (φ z • v) i := by
    filter_upwards [w.chart.open_source.mem_nhds (w.patch_source hy)] with z hz
    exact congrArg (fun a : CoefficientFiber rank => a i) (LocalChartCompactOneForm.roundtrip w.toWindow φ v hz)
  have hd := congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L (EuclideanSpace.single j 1)) he.fderiv_eq
  have hd' : BallPoincare.coordinateGradient (fun z => C2ChartCalculus.oneForm w f z i) y j=
      BallPoincare.coordinateGradient (fun z => (φ z • v) i) y j := by
    simpa only [SmoothWeakGradient.coordinateGradient_apply] using hd
  rw [C2ChartCalculus.derivative_oneForm w f hf hy i j] at hd'
  exact hd'

end
end YangMillsUniqueness.Spatial.LocalChartCompactTestLp
