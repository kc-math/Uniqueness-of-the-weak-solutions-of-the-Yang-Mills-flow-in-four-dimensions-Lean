import YangMillsUniqueness.Geometry.IntrinsicPatchEnergy

/-!
# Intrinsic Lp membership on the actual metric patch

For a measurable one-form or two-tensor coefficient field, its intrinsic
fiber norm lies in Lp for the actual volume if and only if the coordinate
field lies in Euclidean Lp. The result includes p=4 and the endpoints.
Measurability of the vector field is explicit; it is not inferred merely
from measurability of its scalar norm.
-/

namespace YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldIntrinsicEnergy
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem source_le_inverse_density : domainMeasure s.U ≤ ENNReal.ofReal s.densityLower⁻¹ • RiemannianChartVolume.coordinateMeasure p s.U := by
  have hm0 : ENNReal.ofReal s.densityLower ≠ 0 := (ENNReal.ofReal_pos.mpr s.densityLower_pos).ne'
  rw [ENNReal.ofReal_inv_of_pos s.densityLower_pos]
  calc
    domainMeasure s.U = (ENNReal.ofReal s.densityLower)⁻¹ • (ENNReal.ofReal s.densityLower • domainMeasure s.U) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := by
      intro t
      exact mul_le_mul_right (s.density_measure_bounds.1 t) _

theorem memLp_volume_iff {W : Type*} [NormedAddCommGroup W] {f : Domain → W} {q : ℝ≥0∞} :
    MemLp f q (RiemannianChartVolume.coordinateMeasure p s.U) ↔ MemLp f q (domainMeasure s.U) :=
  ⟨fun h => h.of_measure_le_smul ENNReal.ofReal_ne_top s.source_le_inverse_density,
    fun h => h.of_measure_le_smul ENNReal.ofReal_ne_top s.density_measure_bounds.2⟩

private theorem sqrt_comparison {a c d Q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hlo : a ^ 2 ≤ c * Q) (hhi : Q ≤ d * a ^ 2) :
    a ≤ Real.sqrt c * Real.sqrt Q ∧ Real.sqrt Q ≤ Real.sqrt d * a := by
  constructor
  · simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg ha, Real.sqrt_mul hc] using Real.sqrt_le_sqrt hlo
  · simpa only [Real.sqrt_mul hd, Real.sqrt_sq_eq_abs, abs_of_nonneg ha] using Real.sqrt_le_sqrt hhi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def oneNorm (_s : IntrinsicMetricPatch.Patch p) (y : Domain) (A : OneFiber V) : ℝ := Real.sqrt (oneNormSq p y A)
def tensorNorm (_s : IntrinsicMetricPatch.Patch p) (y : Domain) (F : TwoFiber V) : ℝ := Real.sqrt (tensorNormSq p y (fun i j => F i j))

theorem oneNorm_bounds {y : Domain} (hy : y ∈ s.K) (A : OneFiber V) :
    ‖A‖ ≤ Real.sqrt s.traceBound * s.oneNorm y A ∧ s.oneNorm y A ≤ Real.sqrt s.inverseTraceBound * ‖A‖ := by
  apply sqrt_comparison (norm_nonneg A) s.traceBound_pos.le s.inverseTraceBound_pos.le
  · simpa only [PiLp.norm_sq_eq_of_L2] using s.one_lower hy (fun i => A i)
  · simpa only [PiLp.norm_sq_eq_of_L2] using s.one_upper hy (fun i => A i)

theorem tensorNorm_bounds {y : Domain} (hy : y ∈ s.K) (F : TwoFiber V) :
    ‖F‖ ≤ s.traceBound * s.tensorNorm y F ∧ s.tensorNorm y F ≤ s.inverseTraceBound * ‖F‖ := by
  have h := sqrt_comparison (norm_nonneg F) (sq_nonneg s.traceBound) (sq_nonneg s.inverseTraceBound)
    (show ‖F‖ ^ 2 ≤ s.traceBound ^ 2 * tensorNormSq p y (fun i j => F i j) by
      simpa only [PiLp.norm_sq_eq_of_L2] using s.tensor_lower hy (fun i j => F i j))
    (show tensorNormSq p y (fun i j => F i j) ≤ s.inverseTraceBound ^ 2 * ‖F‖ ^ 2 by
      simpa only [PiLp.norm_sq_eq_of_L2] using s.tensor_upper hy (fun i j => F i j))
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg s.traceBound_pos.le, abs_of_nonneg s.inverseTraceBound_pos.le, tensorNorm] using h

theorem memLp_oneNorm_iff {f : Domain → OneFiber V} (hf : AEStronglyMeasurable f (domainMeasure s.U)) {q : ℝ≥0∞} :
    MemLp (fun y => s.oneNorm y (f y)) q (RiemannianChartVolume.coordinateMeasure p s.U) ↔ MemLp f q (domainMeasure s.U) := by
  rw [s.memLp_volume_iff]
  have hn : AEStronglyMeasurable (fun y => s.oneNorm y (f y)) (domainMeasure s.U) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (s.one_aestronglyMeasurable (fun y i => f y i) (fun i =>
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) i).continuous.comp_aestronglyMeasurable hf))
  constructor
  · intro h
    apply h.of_le_mul (c := Real.sqrt s.traceBound) hf
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
    simpa only [oneNorm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using (s.oneNorm_bounds (s.patch_compact hy) (f y)).1
  · intro h
    apply h.of_le_mul (c := Real.sqrt s.inverseTraceBound) hn
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
    simpa only [oneNorm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using (s.oneNorm_bounds (s.patch_compact hy) (f y)).2

theorem memLp_tensorNorm_iff {F : Domain → TwoFiber V} (hF : AEStronglyMeasurable F (domainMeasure s.U)) {q : ℝ≥0∞} :
    MemLp (fun y => s.tensorNorm y (F y)) q (RiemannianChartVolume.coordinateMeasure p s.U) ↔ MemLp F q (domainMeasure s.U) := by
  rw [s.memLp_volume_iff]
  have hn : AEStronglyMeasurable (fun y => s.tensorNorm y (F y)) (domainMeasure s.U) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (s.tensor_aestronglyMeasurable (fun y i j => F y i j) (fun i j =>
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) j).continuous.comp_aestronglyMeasurable
        ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => OneFiber V) i).continuous.comp_aestronglyMeasurable hF)))
  constructor
  · intro h
    apply h.of_le_mul (c := s.traceBound) hF
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
    simpa only [tensorNorm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using (s.tensorNorm_bounds (s.patch_compact hy) (F y)).1
  · intro h
    apply h.of_le_mul (c := s.inverseTraceBound) hn
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
    simpa only [tensorNorm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using (s.tensorNorm_bounds (s.patch_compact hy) (F y)).2

end
end YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
