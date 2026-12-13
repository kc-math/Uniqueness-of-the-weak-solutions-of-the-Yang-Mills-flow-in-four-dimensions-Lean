import YangMillsUniqueness.Geometry.TangentMetricTransition
import YangMillsUniqueness.Geometry.LocalDensityChange

/-!
# Coordinate-independent local Riemannian volume

The density is derived from the actual tangent inner product. A genuine
measure on a manifold patch is its pushforward by the inverse chart.
On every open overlap the two chart constructions are equal measures;
the geometric density law and change of variables prove this equality.
-/

namespace YangMillsUniqueness.Geometry.RiemannianChartVolume
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldSobolevChart Spatial.NonlinearChartMeasure
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

def density (p : M) (y : Domain) : ℝ := by
  classical
  exact if y ∈ (chartAt Domain p).target then ChartMetricGram.density (metric p) y else 0

omit [MeasurableSpace M] [BorelSpace M] in
theorem density_measurable (p : M) : Measurable (density p) := by
  classical
  exact (density_continuousOn p).measurable_piecewise continuous_zero.continuousOn (chartAt Domain p).open_target.measurableSet

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem density_eq (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target) :
    density p y = ChartMetricGram.density (metric p) y := by simp only [density, ite_eq_left hy]

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem density_pos (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target) : 0 < density p y := by
  rw [density_eq p hy]
  exact ChartMetricGram.density_pos (metric_posDef p hy)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem density_nonneg (p : M) (y : Domain) : 0 ≤ density p y := by
  classical
  unfold density
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

def inverse (p : M) (y : Domain) : M := by
  classical
  exact if y ∈ (chartAt Domain p).target then (chartAt Domain p).symm y else p

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem inverse_measurable (p : M) : Measurable (inverse p) := by
  classical
  exact (chartAt Domain p).continuousOn_symm.measurable_piecewise continuous_const.continuousOn
    (chartAt Domain p).open_target.measurableSet

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem inverse_eq (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target) :
    inverse p y = (chartAt Domain p).symm y := by simp only [inverse, ite_eq_left hy]

def coordinateMeasure (p : M) (U : Set Domain) : Measure Domain :=
  (domainMeasure U).withDensity (fun y => ENNReal.ofReal (density p y))
def patchVolume (p : M) (U : Set Domain) : Measure M :=
  Measure.map (inverse p) (coordinateMeasure p U)

omit [MeasurableSpace M] [BorelSpace M] in
theorem coordinate_change (p q : M) {U : Set Domain} (hU : IsOpen U) (hUS : U ⊆ (transition p q).source) :
    Measure.map (point (transition p q)) (coordinateMeasure p U) =
      coordinateMeasure q (transition p q '' U) := by
  apply LocalDensityChange.map_metric_density (transition p q) ((transition_smooth p q).of_le (by simp)) hU hUS
    (density p) (density q) (density_measurable q)
  intro y hy
  rw [density_eq p (hUS hy).1,
    density_eq q ((transition p q).map_source (hUS hy)).1]
  exact TangentMetricTransition.density_covariance p q (hUS hy)

theorem patchVolume_change (p q : M) {U : Set Domain} (hU : IsOpen U) (hUS : U ⊆ (transition p q).source) :
    patchVolume p U = patchVolume q (transition p q '' U) := by
  unfold patchVolume
  rw [← coordinate_change p q hU hUS, Measure.map_map (inverse_measurable q) (point_measurable _)]
  apply Measure.map_congr
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  rw [Function.comp_apply, point_eq _ (hUS hy), inverse_eq p (hUS hy).1,
    inverse_eq q ((transition p q).map_source (hUS hy)).1]
  exact ((chartAt Domain q).left_inv (hUS hy).2).symm

omit [MeasurableSpace M] [BorelSpace M] in
theorem coordinate_integral (p : M) (U : Set Domain) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain → V) :
    (∫ y, f y ∂coordinateMeasure p U) = ∫ y, density p y • f y ∂domainMeasure U := by
  rw [coordinateMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (density_measurable p).ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (ENNReal.ofReal (density p y)).toReal • f y = density p y • f y
    rw [ENNReal.toReal_ofReal (density_nonneg p y)]

end
end YangMillsUniqueness.Geometry.RiemannianChartVolume
