import YangMillsUniqueness.Spatial.NonlinearChartRestriction

/-!
# Actual compact bounds for continuous chart operator fields

The bound is the compact supremum of the actual operator norm. A
measurable extension outside the chart source constructs multiplication
on genuine Lp classes. This is used for differentiated chart coefficients
and for coordinate metric operators, without an assumed multiplier bound.
-/

namespace YangMillsUniqueness.Spatial.CompactChartOperator
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (w : Window) (F : Domain → V →L[ℝ] W) (hF : ContinuousOn F w.chart.source)

def bound : ℝ := max 0 (sSup ((fun x => ‖F x‖) '' w.K))

theorem bound_nonneg : 0 ≤ bound w F := le_max_left _ _

include hF in
theorem norm_le_bound {x : Domain} (hx : x ∈ w.K) : ‖F x‖ ≤ bound w F :=
  (le_csSup (w.compact.image_of_continuousOn (hF.norm.mono w.compact_source)).bddAbove
    (mem_image_of_mem _ hx)).trans (le_max_right _ _)

def field (x : Domain) : V →L[ℝ] W := by
  classical
  exact if x ∈ w.chart.source then F x else 0

theorem field_eq {x : Domain} (hx : x ∈ w.chart.source) : field w F x = F x := by
  simp only [field, ite_eq_left hx]

include hF in
theorem field_measurable : Measurable (field w F) := by
  classical
  exact hF.measurable_piecewise continuous_zero.continuousOn w.chart.open_source.measurableSet

include hF in
theorem field_norm_le : ∀ᵐ x ∂w.sourceMeasure, ‖field w F x‖ ≤ bound w F := by
  filter_upwards [ae_restrict_mem w.open_patch.measurableSet] with x hx
  rw [field_eq w F (w.patch_source hx)]
  exact norm_le_bound w F hF (w.patch_compact hx)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

include hF in
theorem memLp {p : ℝ≥0∞} (q : Lp V p w.sourceMeasure) :
    MemLp (fun x => field w F x (q x)) p w.sourceMeasure := by
  have hm : AEStronglyMeasurable (fun x => field w F x (q x)) w.sourceMeasure :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((field_measurable w F hF).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable q))
  apply ((Lp.memLp q).norm.const_mul (bound w F)).mono' hm
  filter_upwards [field_norm_le w F hF] with x hx
  exact ((field w F x).le_opNorm (q x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def multiply (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.sourceMeasure) : Lp W p w.sourceMeasure :=
  (memLp w F hF q).toLp (fun x => field w F x (q x))

theorem multiply_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.sourceMeasure) :
    multiply w F hF p q =ᵐ[w.sourceMeasure] fun x => F x (q x) := by
  filter_upwards [(memLp w F hF q).coeFn_toLp, ae_restrict_mem w.open_patch.measurableSet] with x he hx
  exact he.trans (by rw [field_eq w F (w.patch_source hx)])

theorem norm_multiply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.sourceMeasure) :
    ‖multiply w F hF p q‖ ≤ bound w F * ‖q‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae w F hF p q, ae_restrict_mem w.open_patch.measurableSet] with x he hx
  rw [he]
  exact ((F x).le_opNorm (q x)).trans
    (mul_le_mul_of_nonneg_right (norm_le_bound w F hF (w.patch_compact hx)) (norm_nonneg _))

private def linear (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp V p w.sourceMeasure →ₗ[ℝ] Lp W p w.sourceMeasure where
  toFun := multiply w F hF p
  map_add' q z := by
    apply Lp.ext
    filter_upwards [multiply_ae w F hF p (q + z), multiply_ae w F hF p q, multiply_ae w F hF p z,
      Lp.coeFn_add q z, Lp.coeFn_add (multiply w F hF p q) (multiply w F hF p z)] with x hqz hq hz hin hout
    rw [hqz, hout, hin]
    change F x (q x + z x) = multiply w F hF p q x + multiply w F hF p z x
    rw [map_add, hq, hz]
  map_smul' a q := by
    apply Lp.ext
    filter_upwards [multiply_ae w F hF p (a • q), multiply_ae w F hF p q,
      Lp.coeFn_smul a q, Lp.coeFn_smul a (multiply w F hF p q)] with x haq hq hin hout
    change multiply w F hF p (a • q) x = (a • multiply w F hF p q) x
    rw [haq, hout, hin]
    change F x (a • q x) = a • multiply w F hF p q x
    rw [map_smul, hq]

def multiplyL (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp V p w.sourceMeasure →L[ℝ] Lp W p w.sourceMeasure :=
  (linear w F hF p).mkContinuous (bound w F) (norm_multiply_le w F hF p)

variable {μ : Measure Domain}

def pullL (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Lp V p μ →L[ℝ] Lp W p w.sourceMeasure :=
  (multiplyL w F hF p).comp (NonlinearChartRestriction.pullFrom w h p hp)

theorem pullL_ae (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : Lp V p μ) : pullL w F hF h p hp q =ᵐ[w.sourceMeasure] fun x => F x (q (point w.chart x)) := by
  filter_upwards [multiply_ae w F hF p (NonlinearChartRestriction.pullFrom w h p hp q),
    NonlinearChartRestriction.pullFrom_ae w h p hp q] with x hm hq
  exact hm.trans (congrArg (F x) hq)

theorem norm_pullL_le (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : Lp V p μ) : ‖pullL w F hF h p hp q‖ ≤ (bound w F * NonlinearChartLp.pullBound w p) * ‖q‖ := by
  exact (norm_multiply_le w F hF p (NonlinearChartRestriction.pullFrom w h p hp q)).trans (by
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (NonlinearChartRestriction.norm_pullFrom_le w h p hp q) (bound_nonneg w F)))

end
end YangMillsUniqueness.Spatial.CompactChartOperator
