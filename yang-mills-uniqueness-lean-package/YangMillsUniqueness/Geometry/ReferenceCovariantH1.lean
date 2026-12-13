import YangMillsUniqueness.Geometry.IntrinsicH1Space
import YangMillsUniqueness.Geometry.CompleteEnergySpace

/-!
# Complete intrinsic H1 energy with a bounded target-reference term

The spatial Christoffel term and target-reference term are both kept.
The latter is an actual continuous L2 operator; concrete coefficient
fields are instantiated separately. No estimate for this operator is
postulated: its operator norm gives the proved comparison constants.
-/

namespace YangMillsUniqueness.Geometry.ReferenceCovariantH1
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
  (L : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U))

def covariant : OneFormH1Space.Space (rank := rank) s.U →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  IntrinsicH1Space.covariant s + L.comp (OneFormH1Space.value s.U)
def bound : ℝ := IntrinsicH1Space.connectionBound (rank := rank) s + ‖L‖

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem bound_nonneg : 0 ≤ bound s L := add_nonneg (IntrinsicH1Space.connectionBound_nonneg s) (norm_nonneg L)

theorem norm_covariant_le (z : OneFormH1Space.Space (rank := rank) s.U) :
    ‖covariant s L z‖ ≤ ‖OneFormH1Space.derivative s.U z‖ + bound s L * ‖OneFormH1Space.value s.U z‖ := by
  calc
    _ ≤ ‖IntrinsicH1Space.covariant s z‖ + ‖L (OneFormH1Space.value s.U z)‖ := norm_add_le _ _
    _ ≤ (‖OneFormH1Space.derivative s.U z‖ + IntrinsicH1Space.connectionBound s * ‖OneFormH1Space.value s.U z‖) +
        ‖L‖ * ‖OneFormH1Space.value s.U z‖ := add_le_add (IntrinsicH1Space.norm_covariant_le s z) (L.le_opNorm _)
    _ = _ := by unfold bound; ring

theorem norm_derivative_le (z : OneFormH1Space.Space (rank := rank) s.U) :
    ‖OneFormH1Space.derivative s.U z‖ ≤ ‖covariant s L z‖ + bound s L * ‖OneFormH1Space.value s.U z‖ := by
  have he : IntrinsicH1Space.covariant s z = covariant s L z - L (OneFormH1Space.value s.U z) := by
    simp only [covariant, add_apply, ContinuousLinearMap.comp_apply, add_sub_cancel_right]
  calc
    _ ≤ ‖IntrinsicH1Space.covariant s z‖ + IntrinsicH1Space.connectionBound s * ‖OneFormH1Space.value s.U z‖ :=
      IntrinsicH1Space.norm_derivative_le s z
    _ = ‖covariant s L z - L (OneFormH1Space.value s.U z)‖ + IntrinsicH1Space.connectionBound s * ‖OneFormH1Space.value s.U z‖ := by rw [he]
    _ ≤ (‖covariant s L z‖ + ‖L (OneFormH1Space.value s.U z)‖) + IntrinsicH1Space.connectionBound s * ‖OneFormH1Space.value s.U z‖ :=
      add_le_add_left (norm_sub_le _ _) _
    _ ≤ (‖covariant s L z‖ + ‖L‖ * ‖OneFormH1Space.value s.U z‖) + IntrinsicH1Space.connectionBound s * ‖OneFormH1Space.value s.U z‖ := by gcongr; exact L.le_opNorm _
    _ = _ := by unfold bound; ring

def energy (z : OneFormH1Space.Space (rank := rank) s.U) : ℝ :=
  s.oneEnergy (OneFormH1Space.value s.U z) + s.tensorEnergy (covariant s L z)
def lower : ℝ := min (s.densityLower / s.traceBound) (s.densityLower / s.traceBound ^ 2) /
  SobolevGraphEnergy.graphFactor (bound s L)
def upper : ℝ := max (s.densityUpper * s.inverseTraceBound) (s.densityUpper * s.inverseTraceBound ^ 2) *
  SobolevGraphEnergy.graphFactor (bound s L)

theorem lower_pos : 0 < lower s L := div_pos
  (lt_min (div_pos s.densityLower_pos s.traceBound_pos) (div_pos s.densityLower_pos (sq_pos_of_pos s.traceBound_pos)))
  (SobolevGraphEnergy.graphFactor_pos _)

theorem energy_bounds (z : OneFormH1Space.Space (rank := rank) s.U) :
    lower s L * ‖z‖ ^ 2 ≤ energy s L z ∧ energy s L z ≤ upper s L * ‖z‖ ^ 2 := by
  have h := SobolevGraphEnergy.intrinsic_graph_bounds
    (norm_nonneg (OneFormH1Space.value s.U z)) (norm_nonneg (OneFormH1Space.derivative s.U z)) (norm_nonneg (covariant s L z))
    (bound_nonneg s L) (norm_covariant_le s L z) (norm_derivative_le s L z)
    (div_pos s.densityLower_pos s.traceBound_pos) (div_pos s.densityLower_pos (sq_pos_of_pos s.traceBound_pos))
    ((mul_nonneg s.densityUpper_pos.le s.inverseTraceBound_pos.le).trans (le_max_left _ _))
    (s.one_integrable_and_bounds (OneFormH1Space.value s.U z)).2 (s.tensor_integrable_and_bounds (covariant s L z)).2
  simpa only [lower, upper, energy, OneFormH1Space.graph_norm_sq] using h

theorem complete (z : ℕ → OneFormH1Space.Space (rank := rank) s.U)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, energy s L (z m - z n) < ε) :
    ∃ w : OneFormH1Space.Space (rank := rank) s.U, Tendsto (fun n => energy s L (z n - w)) atTop (𝓝 0) :=
  CompleteEnergySpace.complete (energy s L) (lower_pos s L) (energy_bounds s L) z hc

end
end YangMillsUniqueness.Geometry.ReferenceCovariantH1
