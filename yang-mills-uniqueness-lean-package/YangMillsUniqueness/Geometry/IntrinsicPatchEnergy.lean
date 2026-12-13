import YangMillsUniqueness.Geometry.IntrinsicEnergyMeasurable
import YangMillsUniqueness.Geometry.WeightedQuadraticEnergy

/-!
# Uniform integrated intrinsic energy comparisons

Actual density-weighted inverse-metric contractions are integrable for
every coordinate L2 class and satisfy positive two-sided bounds. The
integrals equal those in the actual Riemannian chart measure.
-/

namespace YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldIntrinsicEnergy
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev OneFiber (V : Type*) := PiLp 2 (fun _ : Fin 4 => V)
abbrev TwoFiber (V : Type*) := PiLp 2 (fun _ : Fin 4 => OneFiber V)

theorem one_pointwise_bounds {y : Domain} (hy : y ∈ s.K) (A : OneFiber V) :
    (s.densityLower / s.traceBound) * ‖A‖ ^ 2 ≤ RiemannianChartVolume.density p y * oneNormSq p y A ∧
      RiemannianChartVolume.density p y * oneNormSq p y A ≤ (s.densityUpper * s.inverseTraceBound) * ‖A‖ ^ 2 := by
  apply WeightedQuadraticEnergy.weighted_bounds s.traceBound_pos s.densityLower_pos s.densityUpper_pos
    (one_nonneg p (s.compact_target hy) A) (s.densityLower_le hy) (s.density_le_upper hy)
  · simpa only [PiLp.norm_sq_eq_of_L2] using s.one_lower hy (fun i => A i)
  · simpa only [PiLp.norm_sq_eq_of_L2] using s.one_upper hy (fun i => A i)

theorem tensor_pointwise_bounds {y : Domain} (hy : y ∈ s.K) (F : TwoFiber V) :
    (s.densityLower / s.traceBound ^ 2) * ‖F‖ ^ 2 ≤ RiemannianChartVolume.density p y * tensorNormSq p y (fun i j => F i j) ∧
      RiemannianChartVolume.density p y * tensorNormSq p y (fun i j => F i j) ≤ (s.densityUpper * s.inverseTraceBound ^ 2) * ‖F‖ ^ 2 := by
  apply WeightedQuadraticEnergy.weighted_bounds (sq_pos_of_pos s.traceBound_pos) s.densityLower_pos s.densityUpper_pos
    (tensor_nonneg p (s.compact_target hy) (fun i j => F i j)) (s.densityLower_le hy) (s.density_le_upper hy)
  · simpa only [PiLp.norm_sq_eq_of_L2] using s.tensor_lower hy (fun i j => F i j)
  · simpa only [PiLp.norm_sq_eq_of_L2] using s.tensor_upper hy (fun i j => F i j)

def oneIntegrand (a : Lp (OneFiber V) 2 (domainMeasure s.U)) (y : Domain) : ℝ :=
  RiemannianChartVolume.density p y * oneNormSq p y (a y)
def tensorIntegrand (F : Lp (TwoFiber V) 2 (domainMeasure s.U)) (y : Domain) : ℝ :=
  RiemannianChartVolume.density p y * tensorNormSq p y (fun i j => F y i j)
def oneEnergy (a : Lp (OneFiber V) 2 (domainMeasure s.U)) : ℝ := ∫ y, s.oneIntegrand a y ∂domainMeasure s.U
def tensorEnergy (F : Lp (TwoFiber V) 2 (domainMeasure s.U)) : ℝ := ∫ y, s.tensorIntegrand F y ∂domainMeasure s.U

theorem one_integrable_and_bounds (a : Lp (OneFiber V) 2 (domainMeasure s.U)) :
    Integrable (s.oneIntegrand a) (domainMeasure s.U) ∧
      (s.densityLower / s.traceBound) * ‖a‖ ^ 2 ≤ s.oneEnergy a ∧
      s.oneEnergy a ≤ (s.densityUpper * s.inverseTraceBound) * ‖a‖ ^ 2 := by
  have hm : AEStronglyMeasurable (s.oneIntegrand a) (domainMeasure s.U) :=
    (RiemannianChartVolume.density_measurable p).aestronglyMeasurable.mul
      (s.one_aestronglyMeasurable (fun y i => a y i) (fun i =>
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a)))
  apply WeightedQuadraticEnergy.integral_bounds (domainMeasure s.U) a (s.oneIntegrand a) hm
    (div_nonneg s.densityLower_pos.le s.traceBound_pos.le)
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  exact s.one_pointwise_bounds (s.patch_compact hy) (a y)

theorem tensor_integrable_and_bounds (F : Lp (TwoFiber V) 2 (domainMeasure s.U)) :
    Integrable (s.tensorIntegrand F) (domainMeasure s.U) ∧
      (s.densityLower / s.traceBound ^ 2) * ‖F‖ ^ 2 ≤ s.tensorEnergy F ∧
      s.tensorEnergy F ≤ (s.densityUpper * s.inverseTraceBound ^ 2) * ‖F‖ ^ 2 := by
  have hm : AEStronglyMeasurable (s.tensorIntegrand F) (domainMeasure s.U) :=
    (RiemannianChartVolume.density_measurable p).aestronglyMeasurable.mul
      (s.tensor_aestronglyMeasurable (fun y i j => F y i j) (fun i j =>
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) j).continuous.comp_aestronglyMeasurable
          ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => OneFiber V) i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F))))
  apply WeightedQuadraticEnergy.integral_bounds (domainMeasure s.U) F (s.tensorIntegrand F) hm
    (div_nonneg s.densityLower_pos.le (sq_nonneg _))
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  exact s.tensor_pointwise_bounds (s.patch_compact hy) (F y)

theorem oneEnergy_eq_volume (a : Lp (OneFiber V) 2 (domainMeasure s.U)) :
    s.oneEnergy a = ∫ y, oneNormSq p y (a y) ∂RiemannianChartVolume.coordinateMeasure p s.U := by
  simpa only [oneEnergy, oneIntegrand, smul_eq_mul] using
    (RiemannianChartVolume.coordinate_integral p s.U (fun y => oneNormSq p y (a y))).symm

theorem tensorEnergy_eq_volume (F : Lp (TwoFiber V) 2 (domainMeasure s.U)) :
    s.tensorEnergy F = ∫ y, tensorNormSq p y (fun i j => F y i j) ∂RiemannianChartVolume.coordinateMeasure p s.U := by
  simpa only [tensorEnergy, tensorIntegrand, smul_eq_mul] using
    (RiemannianChartVolume.coordinate_integral p s.U (fun y => tensorNormSq p y (fun i j => F y i j))).symm

end
end YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
