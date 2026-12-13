import YangMillsUniqueness.Spatial.NonlinearChartMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Genuine Lp composition by the actual nonlinear chart

The two compositions are inverse bounded linear maps for every finite
exponent at least one, including two and four. The bounds use the actual
Jacobian extrema proved in NonlinearChartMeasure. Representatives and
inverse identities are justified with the derived null-set transport.
-/

namespace YangMillsUniqueness.Spatial.NonlinearChartLp
noncomputable section
open MeasureTheory Set Filter Geometry WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {V : Type*} [NormedAddCommGroup V] (w : Window)

theorem memLp_pull {p : ℝ≥0∞} {f : Domain → V} (hf : MemLp f p w.targetMeasure) :
    MemLp (f ∘ point w.chart) p w.sourceMeasure :=
  (hf.of_measure_le_smul ENNReal.ofReal_ne_top w.map_source_le).comp_of_map
    (point_measurable _).aemeasurable

theorem memLp_push {p : ℝ≥0∞} {f : Domain → V} (hf : MemLp f p w.sourceMeasure) :
    MemLp (f ∘ point w.chart.symm) p w.targetMeasure :=
  (hf.of_measure_le_smul ENNReal.ofReal_ne_top w.map_inverse_le).comp_of_map
    (point_measurable _).aemeasurable

def pull (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.targetMeasure) : Lp V p w.sourceMeasure :=
  (memLp_pull w (Lp.memLp q)).toLp (q ∘ point w.chart)

def push (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.sourceMeasure) : Lp V p w.targetMeasure :=
  (memLp_push w (Lp.memLp q)).toLp (q ∘ point w.chart.symm)

theorem pull_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.targetMeasure) :
    pull w p q =ᵐ[w.sourceMeasure] fun x => q (point w.chart x) :=
  (memLp_pull w (Lp.memLp q)).coeFn_toLp

theorem push_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.sourceMeasure) :
    push w p q =ᵐ[w.targetMeasure] fun y => q (point w.chart.symm y) :=
  (memLp_push w (Lp.memLp q)).coeFn_toLp

theorem pull_push (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.sourceMeasure) :
    pull w p (push w p q) = q := by
  apply Lp.ext
  filter_upwards [pull_ae w p (push w p q), w.quasi_forward.ae (push_ae w p q),
    ae_restrict_mem w.open_patch.measurableSet] with x hp hq hx
  exact hp.trans (hq.trans (congrArg q (w.point_left_inv hx)))

theorem push_pull (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lp V p w.targetMeasure) :
    push w p (pull w p q) = q := by
  apply Lp.ext
  filter_upwards [push_ae w p (pull w p q), w.quasi_inverse.ae (pull_ae w p q),
    ae_restrict_mem w.image_open.measurableSet] with y hp hq hy
  exact hp.trans (hq.trans (congrArg q (w.point_right_inv hy)))

def pullBound (p : ℝ≥0∞) : ℝ := (ENNReal.ofReal w.lower⁻¹ ^ ((1 / p).toReal)).toReal
def pushBound (p : ℝ≥0∞) : ℝ := (ENNReal.ofReal w.upper ^ ((1 / p).toReal)).toReal

private theorem norm_comp_le {μ ν : Measure Domain} {f : Domain → Domain} {C : ℝ}
    (hf : Measurable f) (hmap : Measure.map f μ ≤ ENNReal.ofReal C • ν)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (q : Lp V p ν) (q' : Lp V p μ)
    (he : q' =ᵐ[μ] fun x => q (f x)) :
    ‖q'‖ ≤ (ENNReal.ofReal C ^ ((1 / p).toReal)).toReal * ‖q‖ := by
  have hm := (Lp.memLp q).of_measure_le_smul ENNReal.ofReal_ne_top hmap
  have hle : eLpNorm q' p μ ≤ eLpNorm q p (ENNReal.ofReal C • ν) := by
    rw [eLpNorm_congr_ae he]
    change eLpNorm ((q : Domain → V) ∘ f) p μ ≤ _
    rw [← eLpNorm_map_measure hm.aestronglyMeasurable hf.aemeasurable]
    exact eLpNorm_mono_measure q hmap
  have hfin := ((Lp.memLp q).smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top).ne
  have hreal := ENNReal.toReal_mono hfin hle
  rw [eLpNorm_smul_measure_of_ne_top hp q (ENNReal.ofReal C)
    (Lp.aestronglyMeasurable q), smul_eq_mul, ENNReal.toReal_mul] at hreal
  exact hreal

theorem norm_pull_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (q : Lp V p w.targetMeasure) :
    ‖pull w p q‖ ≤ pullBound w p * ‖q‖ :=
  norm_comp_le (point_measurable _) w.map_source_le p hp q _ (pull_ae w p q)

theorem norm_push_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (q : Lp V p w.sourceMeasure) :
    ‖push w p q‖ ≤ pushBound w p * ‖q‖ :=
  norm_comp_le (point_measurable _) w.map_inverse_le p hp q _ (push_ae w p q)

variable [NormedSpace ℝ V]

private def linearEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp V p w.targetMeasure ≃ₗ[ℝ] Lp V p w.sourceMeasure where
  toFun := pull w p
  invFun := push w p
  left_inv := push_pull w p
  right_inv := pull_push w p
  map_add' q z := by
    apply Lp.ext
    filter_upwards [pull_ae w p (q + z), pull_ae w p q, pull_ae w p z,
      Lp.coeFn_add (pull w p q) (pull w p z), w.quasi_forward.ae (Lp.coeFn_add q z)]
      with x hqz hq hz hout hin
    rw [hqz, hout, hin]
    change q (point w.chart x) + z (point w.chart x) = pull w p q x + pull w p z x
    rw [hq, hz]
  map_smul' a q := by
    apply Lp.ext
    filter_upwards [pull_ae w p (a • q), pull_ae w p q, Lp.coeFn_smul a (pull w p q),
      w.quasi_forward.ae (Lp.coeFn_smul a q)] with x haq hq hout hin
    change pull w p (a • q) x = (a • pull w p q) x
    rw [haq, hout, hin]
    change a • q (point w.chart x) = a • pull w p q x
    rw [hq]

def equivalence (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Lp V p w.targetMeasure ≃L[ℝ] Lp V p w.sourceMeasure :=
  (linearEquiv w p).toContinuousLinearEquivOfBounds (pullBound w p) (pushBound w p)
    (norm_pull_le w p hp) (norm_push_le w p hp)

theorem equivalence_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (q : Lp V p w.targetMeasure) :
    equivalence w p hp q =ᵐ[w.sourceMeasure] fun x => q (point w.chart x) :=
  pull_ae w p q

theorem inverse_equivalence_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : Lp V p w.sourceMeasure) :
    (equivalence w p hp).symm q =ᵐ[w.targetMeasure] fun x => q (point w.chart.symm x) :=
  push_ae w p q

end
end YangMillsUniqueness.Spatial.NonlinearChartLp
