import YangMillsUniqueness.Spatial.NonlinearChartLp

/-!
# Actual restriction followed by nonlinear chart composition

The chart image may be a proper subset of the ball carrying a gauge.
Measure restriction constructs a contraction on actual Lp classes; its
composition with the proved chart equivalence has the same Jacobian
bound. The ambient-measure hypothesis is only measure domination, and
is supplied by literal set inclusion for Euclidean ball sources.
-/

namespace YangMillsUniqueness.Spatial.NonlinearChartRestriction
noncomputable section
open MeasureTheory Filter Geometry WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  {μ ν : Measure X}

def restrict (h : ν ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p μ) : Lp V p ν :=
  ((Lp.memLp q).mono_measure h).toLp q

theorem restrict_ae (h : ν ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p μ) :
    restrict h p q =ᵐ[ν] q :=
  ((Lp.memLp q).mono_measure h).coeFn_toLp

theorem norm_restrict_le (h : ν ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p μ) :
    ‖restrict h p q‖ ≤ ‖q‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (restrict_ae h p q), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp q).ne (eLpNorm_mono_measure q h)

variable [NormedSpace ℝ V]

private def restrictLinear (h : ν ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp V p μ →ₗ[ℝ] Lp V p ν where
  toFun := restrict h p
  map_add' q z := by
    apply Lp.ext
    filter_upwards [restrict_ae h p (q + z), restrict_ae h p q, restrict_ae h p z,
      Lp.coeFn_add (restrict h p q) (restrict h p z), ae_mono h (Lp.coeFn_add q z)]
      with x hqz hq hz hout hin
    rw [hqz, hout, hin]
    change q x + z x = restrict h p q x + restrict h p z x
    rw [hq, hz]
  map_smul' a q := by
    apply Lp.ext
    filter_upwards [restrict_ae h p (a • q), restrict_ae h p q,
      Lp.coeFn_smul a (restrict h p q), ae_mono h (Lp.coeFn_smul a q)] with x haq hq hout hin
    change restrict h p (a • q) x = (a • restrict h p q) x
    rw [haq, hout, hin]
    change a • q x = a • restrict h p q x
    rw [hq]

def restrictL (h : ν ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp V p μ →L[ℝ] Lp V p ν :=
  (restrictLinear h p).mkContinuous 1 (fun q => by
    change ‖restrict h p q‖ ≤ 1 * ‖q‖
    simpa only [one_mul] using norm_restrict_le h p q)

theorem restrictL_ae (h : ν ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p μ) :
    restrictL h p q =ᵐ[ν] q := restrict_ae h p q

variable (w : Window) {μ : Measure Domain}

def pullFrom (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Lp V p μ →L[ℝ] Lp V p w.sourceMeasure :=
  (NonlinearChartLp.equivalence w p hp).toContinuousLinearMap.comp (restrictL h p)

theorem pullFrom_ae (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : Lp V p μ) : pullFrom w h p hp q =ᵐ[w.sourceMeasure] fun x => q (point w.chart x) :=
  (NonlinearChartLp.pull_ae w p (restrictL h p q)).trans
    (w.quasi_forward.ae (restrictL_ae h p q))

theorem norm_pullFrom_le (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : Lp V p μ) : ‖pullFrom w h p hp q‖ ≤ NonlinearChartLp.pullBound w p * ‖q‖ :=
  (NonlinearChartLp.norm_pull_le w p hp (restrictL h p q)).trans
    (mul_le_mul_of_nonneg_left (norm_restrict_le h p q) ENNReal.toReal_nonneg)

theorem quasiFrom (h : w.targetMeasure ≤ μ) :
    QuasiMeasurePreserving (point w.chart) w.sourceMeasure μ :=
  ⟨point_measurable _, w.quasi_forward.absolutelyContinuous.trans h.absolutelyContinuous⟩

end
end YangMillsUniqueness.Spatial.NonlinearChartRestriction
