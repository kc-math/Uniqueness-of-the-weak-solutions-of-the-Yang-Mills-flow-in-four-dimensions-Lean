import YangMillsUniqueness.Spatial.NonlinearChartRestriction
import YangMillsUniqueness.Analysis.ConstructedCoulombPointwise
import YangMillsUniqueness.Analysis.WeakTimeDerivativeMap

/-!
# Nonlinear chart transport of the constructed rough temporal gauge

The image of the actual chart window lies in the source ball. Restriction
and composition construct the same raw gauge, velocity and generator on
the window. Their common full-measure time regularity and group/ODE
identities are transported. Genuine L2 paths retain the primitive and
weak derivative, and the same generator has an actual L2-time/L4-space
class with the derived Jacobian bound. Spatial Sobolev chain rules and
the transformed spatial PDE are not asserted by this temporal result.
-/

namespace YangMillsUniqueness.ConstructedGaugeChart
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment HilbertCurvature NonlinearChartMeasure
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (w : Window) {c : Domain} {r : ℝ} (hw : w.image ⊆ ball c r)

include hw in
theorem image_measure_le : w.targetMeasure ≤ domainMeasure (ball c r) :=
  Measure.restrict_mono_set volume hw

def pullL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Lp V p (domainMeasure (ball c r)) →L[ℝ] Lp V p w.sourceMeasure :=
  NonlinearChartRestriction.pullFrom w (image_measure_le w hw) p hp

theorem pullL_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (q : Lp V p (domainMeasure (ball c r))) :
    pullL w hw p hp q =ᵐ[w.sourceMeasure] fun x => q (point w.chart x) :=
  NonlinearChartRestriction.pullFrom_ae w (image_measure_le w hw) p hp q

include hw in
theorem ae_from {P : Domain → Prop} (h : ∀ᵐ x ∂domainMeasure (ball c r), P x) :
    ∀ᵐ x ∂w.sourceMeasure, P (point w.chart x) :=
  (NonlinearChartRestriction.quasiFrom w (image_measure_le w hw)).ae h

variable {rank : ℕ} {T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0 < T}
  {A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))}
  {F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G c r T ρ hT A F S₀ W)

def gauge (t : ℝ) (x : Domain) : MatrixFiber rank :=
  ConstructedCoulombPointwise.gauge O t (point w.chart x)
def velocity (t : ℝ) (x : Domain) : MatrixFiber rank :=
  ConstructedCoulombPointwise.velocity O t (point w.chart x)
def generator (t : ℝ) (x : Domain) : MatrixFiber rank :=
  ConstructedCoulombPointwise.generator O t (point w.chart x)

theorem gauge_joint : StronglyMeasurable (Function.uncurry (gauge w O)) :=
  (ConstructedCoulombPointwise.gauge_joint O).comp_measurable
    (measurable_fst.prodMk ((point_measurable _).comp measurable_snd))
theorem velocity_joint : StronglyMeasurable (Function.uncurry (velocity w O)) :=
  (ConstructedCoulombPointwise.velocity_joint O).comp_measurable
    (measurable_fst.prodMk ((point_measurable _).comp measurable_snd))
theorem generator_joint : StronglyMeasurable (Function.uncurry (generator w O)) :=
  (ConstructedCoulombPointwise.generator_joint O).comp_measurable
    (measurable_fst.prodMk ((point_measurable _).comp measurable_snd))

theorem gauge_initial (x : Domain) : gauge w O 0 x = S₀ (point w.chart x) :=
  ConstructedCoulombPointwise.gauge_initial O _

def path : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 w.sourceMeasure) :=
  ⟨fun t => pullL w hw 2 (by norm_num) (O.node t).gauge.val,
    (pullL w hw 2 (by norm_num)).continuous.comp
      (continuous_subtype_val.comp O.gauge_continuous)⟩

theorem path_ae (t : Icc (0 : ℝ) T) : path w hw O t =ᵐ[w.sourceMeasure] gauge w O t := by
  change (pullL w hw 2 (by norm_num) (O.node t).gauge.val : Domain → MatrixFiber rank) =ᵐ[w.sourceMeasure]
    fun x => ConstructedCoulombPointwise.gauge O t (point w.chart x)
  filter_upwards [pullL_ae w hw 2 (by norm_num) (O.node t).gauge.val,
    ae_from w hw (ConstructedCoulombPointwise.gauge_ae O t)] with x hp hg
  exact hp.trans hg.symm

theorem path_initial : path w hw O ⟨0, le_rfl, hT.le⟩ = pullL w hw 2 (by norm_num) S₀ :=
  congrArg (pullL w hw 2 (by norm_num)) O.initial

def spatialVelocity (t : ℝ) : Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  pullL w hw 2 (by norm_num) (O.velocity t)

theorem spatialVelocity_ae (t : ℝ) : spatialVelocity w hw O t =ᵐ[w.sourceMeasure] velocity w O t :=
  (pullL_ae w hw 2 (by norm_num) (O.velocity t)).trans
    (ae_from w hw (ConstructedCoulombPointwise.velocity_ae O t).symm)

theorem spatialVelocity_memLp : MemLp (spatialVelocity w hw O) 2 (volume.restrict (Icc 0 T)) :=
  ((Lp.memLp O.velocity).mono_measure Measure.restrict_le_self).continuousLinearMap_comp
    (pullL w hw 2 (by norm_num))

theorem path_primitive (t : Icc (0 : ℝ) T) :
    path w hw O t - pullL w hw 2 (by norm_num) S₀ = ∫ u in 0..(t : ℝ), spatialVelocity w hw O u := by
  have hv : IntervalIntegrable (fun u => O.velocity u) volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.property.1).mpr
      (integrableOn_Lp_of_measure_ne_top O.velocity (by norm_num) measure_Icc_lt_top.ne)
  change pullL w hw 2 (by norm_num) (O.node t).gauge.val - _ = _
  rw [← map_sub, O.gauge_primitive t]
  exact ((pullL w hw 2 (by norm_num)).intervalIntegral_comp_comm hv).symm

theorem path_weak_derivative :
    Model.HasWeakTimeDerivative (ContinuousTimeLpTest.clamped hT.le (path w hw O))
      (spatialVelocity w hw O) T := by
  apply PointwiseBochnerPrimitive.weak_derivative_of_primitive hT.le (spatialVelocity_memLp w hw O)
  intro t ht
  change path w hw O (projIcc 0 T hT.le t) - _ = _
  rw [projIcc_of_mem hT.le ht]
  exact path_primitive w hw O ⟨t, ht⟩

include hw in
theorem ae_time_regular : ∀ᵐ x ∂w.sourceMeasure,
    MemLp (fun t => velocity w O t x) 2 (volume.restrict (Icc 0 T)) ∧
    ContinuousOn (fun t => gauge w O t x) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, gauge w O t x - gauge w O 0 x = ∫ u in 0..t, velocity w O u x :=
  ae_from w hw (ConstructedCoulombPointwise.ae_time_regular O)

include hw in
theorem ae_weak_time_derivative : ∀ᵐ x ∂w.sourceMeasure,
    Model.HasWeakTimeDerivative (fun t => gauge w O t x) (fun t => velocity w O t x) T :=
  ae_from w hw (ConstructedCoulombPointwise.ae_weak_time_derivative O)

include hw in
theorem ae_all_group_constraints : ∀ᵐ x ∂w.sourceMeasure, ∀ t : Icc (0 : ℝ) T,
    gauge w O t x ∈ G.carrier ∧ gauge w O t x * MatrixFiber.transpose (gauge w O t x) = 1 ∧
      MatrixFiber.transpose (gauge w O t x) * gauge w O t x = 1 :=
  ae_from w hw (ConstructedCoulombPointwise.ae_all_group_constraints O)

include hw in
theorem ae_generator_skew : ∀ᵐ x ∂w.sourceMeasure, ∀ᵐ t ∂volume.restrict (Icc 0 T),
    MatrixFiber.transpose (generator w O t x) = -generator w O t x :=
  ae_from w hw (ConstructedCoulombPointwise.ae_generator_skew O)

include hw in
theorem ae_generator_equation : ∀ᵐ x ∂w.sourceMeasure, ∀ᵐ t ∂volume.restrict (Icc 0 T),
    velocity w O t x = gauge w O t x * generator w O t x :=
  ae_from w hw (ConstructedCoulombPointwise.ae_generator_equation O)

def critical (t : ℝ) : Lp (MatrixFiber rank) 4 w.sourceMeasure :=
  pullL w hw 4 (by norm_num) (O.temporal.critical t)

theorem critical_memLp : MemLp (critical w hw O) 2 (volume.restrict (Icc 0 T)) :=
  (Lp.memLp O.temporal.critical).continuousLinearMap_comp (pullL w hw 4 (by norm_num))

theorem norm_critical_le (t : ℝ) :
    ‖critical w hw O t‖ ≤ NonlinearChartLp.pullBound w 4 * ‖O.temporal.critical t‖ :=
  NonlinearChartRestriction.norm_pullFrom_le w (image_measure_le w hw) 4 (by norm_num) _

theorem critical_generator_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    critical w hw O t =ᵐ[w.sourceMeasure] generator w O t := by
  have hc := O.critical_generator_ae
  rw [restrict_Ioo_eq_restrict_Icc] at hc
  filter_upwards [hc] with t ht
  exact (pullL_ae w hw 4 (by norm_num) (O.temporal.critical t)).trans
    (ae_from w hw (ht.trans (ConstructedCoulombPointwise.generator_ae O t).symm))

end
end YangMillsUniqueness.ConstructedGaugeChart
