import YangMillsUniqueness.Geometry.IntrinsicPatchEnergy
import YangMillsUniqueness.Geometry.ManifoldMetricCovariant
import YangMillsUniqueness.Geometry.SobolevGraphEnergy
import YangMillsUniqueness.Spatial.OneFormH1Space

/-!
# Complete local H1 spaces with the actual intrinsic energy comparison

The complete Hilbert space is the actual weak derivative graph. Its
intrinsic energy uses the metric volume and the genuine Christoffel
covariant derivative. Positive two-sided constants identify the graph
topology with this energy, including its Cauchy completeness.

The correction is Levi--Civita on spatial indices in a fixed matrix
frame. A general target-bundle reference connection has an additional
lower-order term; its geometric construction is not asserted here.
-/

namespace YangMillsUniqueness.Geometry.IntrinsicH1Space
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : Patch p) {rank : ℕ}

abbrev Space := OneFormH1Space.Space (rank := rank) s.U
def value : Space (rank := rank) s →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure s.U) := OneFormH1Space.value s.U
def derivative : Space (rank := rank) s →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) := OneFormH1Space.derivative s.U

def christoffel : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  ChartCovariantL2.christoffelL s.window (metric p) (ManifoldMetricCovariant.metric_c1 p)
    (fun _ hy => metric_posDef p hy)
def covariant : Space (rank := rank) s →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  derivative s - (christoffel s).comp (value s)
def connectionBound : ℝ := Spatial.CompactChartOperator.bound s.window
  (ChartCovariantL2.operatorField (rank := rank) (metric p))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem connectionBound_nonneg : 0 ≤ (connectionBound (rank := rank) s) := Spatial.CompactChartOperator.bound_nonneg _ _

theorem norm_covariant_le (z : Space (rank := rank) s) :
    ‖(covariant s) z‖ ≤ ‖(derivative s) z‖ + (connectionBound (rank := rank) s) * ‖(value s) z‖ :=
  ChartCovariantL2.norm_covariant_le s.window (metric p) (ManifoldMetricCovariant.metric_c1 p)
    (fun _ hy => metric_posDef p hy) _ _

theorem norm_derivative_le (z : Space (rank := rank) s) :
    ‖(derivative s) z‖ ≤ ‖(covariant s) z‖ + (connectionBound (rank := rank) s) * ‖(value s) z‖ :=
  ChartCovariantL2.norm_coordinate_le s.window (metric p) (ManifoldMetricCovariant.metric_c1 p)
    (fun _ hy => metric_posDef p hy) _ _

def energy (z : Space (rank := rank) s) : ℝ := s.oneEnergy ((value s) z) + s.tensorEnergy ((covariant s) z)
def lower : ℝ := min (s.densityLower / s.traceBound) (s.densityLower / s.traceBound ^ 2) /
  SobolevGraphEnergy.graphFactor ((connectionBound (rank := rank) s))
def upper : ℝ := max (s.densityUpper * s.inverseTraceBound) (s.densityUpper * s.inverseTraceBound ^ 2) *
  SobolevGraphEnergy.graphFactor ((connectionBound (rank := rank) s))

theorem lower_pos : 0 < (lower (rank := rank) s) := div_pos
  (lt_min (div_pos s.densityLower_pos s.traceBound_pos) (div_pos s.densityLower_pos (sq_pos_of_pos s.traceBound_pos)))
  (SobolevGraphEnergy.graphFactor_pos _)

theorem energy_bounds (z : Space (rank := rank) s) : (lower (rank := rank) s) * ‖z‖ ^ 2 ≤ (energy s) z ∧
    (energy s) z ≤ (upper (rank := rank) s) * ‖z‖ ^ 2 := by
  have h := SobolevGraphEnergy.intrinsic_graph_bounds
    (norm_nonneg ((value s) z)) (norm_nonneg ((derivative s) z)) (norm_nonneg ((covariant s) z))
    ((connectionBound_nonneg (rank := rank) s)) ((norm_covariant_le s) z) ((norm_derivative_le s) z)
    (div_pos s.densityLower_pos s.traceBound_pos) (div_pos s.densityLower_pos (sq_pos_of_pos s.traceBound_pos))
    ((mul_nonneg s.densityUpper_pos.le s.inverseTraceBound_pos.le).trans (le_max_left _ _))
    (s.one_integrable_and_bounds ((value s) z)).2 (s.tensor_integrable_and_bounds ((covariant s) z)).2
  simpa only [lower, upper, energy, OneFormH1Space.graph_norm_sq, value, derivative] using h

theorem energy_nonneg (z : Space (rank := rank) s) : 0 ≤ (energy s) z :=
  (mul_nonneg ((lower_pos (rank := rank) s)).le (sq_nonneg ‖z‖)).trans ((energy_bounds s) z).1

theorem energy_sub_tendsto_zero {z : ℕ → Space (rank := rank) s} {w : Space (rank := rank) s}
    (hz : Tendsto z atTop (𝓝 w)) : Tendsto (fun n => (energy s) (z n - w)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n => (upper (rank := rank) s) * ‖z n - w‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := (upper (rank := rank) s))).mul ((hz.sub (tendsto_const_nhds (x := w))).norm.pow 2)
  exact squeeze_zero (fun n => (energy_nonneg s) (z n - w)) (fun n => ((energy_bounds s) (z n - w)).2) hn

theorem intrinsic_complete (z : ℕ → Space (rank := rank) s)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (energy s) (z m - z n) < ε) :
    ∃ w : Space (rank := rank) s, Tendsto (fun n => (energy s) (z n - w)) atTop (𝓝 0) := by
  have hC : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc ((lower (rank := rank) s) * ε ^ 2) (mul_pos ((lower_pos (rank := rank) s)) (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h := ((energy_bounds s) (z m - z n)).1
    have hh := hN m hm n hn
    have hsq : ‖z m - z n‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_right₀ (lower_pos (rank := rank) s)).mp (h.trans_lt hh)
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨w, (energy_sub_tendsto_zero s) hw⟩

end
end YangMillsUniqueness.Geometry.IntrinsicH1Space
