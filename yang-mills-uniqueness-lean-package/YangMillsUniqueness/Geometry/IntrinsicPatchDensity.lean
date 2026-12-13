import YangMillsUniqueness.Geometry.IntrinsicMetricPatch
import YangMillsUniqueness.Geometry.RiemannianChartVolume

/-! Actual positive compact density bounds and coefficient measurability
on the same intrinsic metric patch. Global extensions are measurable
and are used only to choose representatives outside the chart domain. -/

namespace YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

def densityLower : ℝ := sInf (ChartMetricGram.density (metric p) '' s.K)
def densityUpper : ℝ := sSup (ChartMetricGram.density (metric p) '' s.K)

def inverseCoefficient (_s : IntrinsicMetricPatch.Patch p) (i j : Fin 4) (y : Domain) : ℝ := by
  classical
  exact if y ∈ (chartAt Domain p).target then (metric p y)⁻¹ i j else 0

theorem inverseCoefficient_ae (i j : Fin 4) :
    s.inverseCoefficient i j =ᵐ[domainMeasure s.U] fun y => (metric p y)⁻¹ i j := by
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
  simp only [inverseCoefficient, ite_eq_left (s.patch_target hy)]

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem inverseCoefficient_measurable (i j : Fin 4) : Measurable (s.inverseCoefficient i j) := by
  classical
  exact (continuousOn_pi.mp (continuousOn_pi.mp (inverse_continuousOn (p := p)) i) j).measurable_piecewise
    continuous_zero.continuousOn (chartAt Domain p).open_target.measurableSet

theorem densityLower_pos : 0 < s.densityLower := by
  obtain ⟨y, hy, he⟩ := (s.compact.image_of_continuousOn
    ((density_continuousOn p).mono s.compact_target)).sInf_mem (s.nonempty.image _)
  change 0 < sInf (ChartMetricGram.density (metric p) '' s.K)
  rw [← he]
  exact ChartMetricGram.density_pos (metric_posDef p (s.compact_target hy))

theorem densityUpper_pos : 0 < s.densityUpper := by
  obtain ⟨y, hy, he⟩ := (s.compact.image_of_continuousOn
    ((density_continuousOn p).mono s.compact_target)).sSup_mem (s.nonempty.image _)
  change 0 < sSup (ChartMetricGram.density (metric p) '' s.K)
  rw [← he]
  exact ChartMetricGram.density_pos (metric_posDef p (s.compact_target hy))

theorem densityLower_le {y : Domain} (hy : y ∈ s.K) : s.densityLower ≤ RiemannianChartVolume.density p y := by
  rw [RiemannianChartVolume.density_eq p (s.compact_target hy)]
  exact csInf_le (s.compact.image_of_continuousOn
    ((density_continuousOn p).mono s.compact_target)).bddBelow (mem_image_of_mem _ hy)

theorem density_le_upper {y : Domain} (hy : y ∈ s.K) : RiemannianChartVolume.density p y ≤ s.densityUpper := by
  rw [RiemannianChartVolume.density_eq p (s.compact_target hy)]
  exact le_csSup (s.compact.image_of_continuousOn
    ((density_continuousOn p).mono s.compact_target)).bddAbove (mem_image_of_mem _ hy)

theorem density_measure_bounds :
    ENNReal.ofReal s.densityLower • domainMeasure s.U ≤ RiemannianChartVolume.coordinateMeasure p s.U ∧
      RiemannianChartVolume.coordinateMeasure p s.U ≤ ENNReal.ofReal s.densityUpper • domainMeasure s.U := by
  constructor
  · rw [RiemannianChartVolume.coordinateMeasure, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (s.densityLower_le (s.patch_compact hy))
  · rw [RiemannianChartVolume.coordinateMeasure, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (s.density_le_upper (s.patch_compact hy))

end
end YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
