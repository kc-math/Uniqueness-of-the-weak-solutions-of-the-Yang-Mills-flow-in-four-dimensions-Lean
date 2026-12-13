import YangMillsUniqueness.Geometry.IntrinsicPatchEnergy
import YangMillsUniqueness.Geometry.PrincipalFrameCocycle
import YangMillsUniqueness.Gauge.TensorCurvatureTransfer

/-! Curvature conjugation preserves the actual inverse-metric energy,
not merely the Euclidean coefficient norm. The compact metric bounds
also give the precise factor needed by the Euclidean gauge theorem. -/

namespace YangMillsUniqueness.Geometry.IntrinsicCurvatureGauge
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldIntrinsicEnergy
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p : M} (s : Patch p) (G : ClosedMatrixGroup rank)

theorem tensorNormSq_action (y : Domain) (Q : MatrixFiber rank) (hQ : Q ∈ G.carrier)
    (F : HilbertCurvature.TensorFiber rank) :
    tensorNormSq p y (fun i j => TensorCurvatureTransfer.action Q F i j) = tensorNormSq p y (fun i j => F i j) := by
  have hi (X Y : MatrixFiber rank) :
      inner ℝ (MatrixFiber.transpose Q*X*Q) (MatrixFiber.transpose Q*Y*Q) = inner ℝ X Y := by
    simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose] using
      PrincipalFrameCocycle.conjugate_inner G (G.transpose_mem hQ) X Y
  simp only [tensorNormSq,TensorCurvatureTransfer.action_apply,hi]

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

def curvatureFactor : ℝ := s.traceBound ^ 2 / s.densityLower

theorem curvatureFactor_pos : 0 < curvatureFactor s := div_pos (sq_pos_of_pos s.traceBound_pos) s.densityLower_pos

theorem norm_sq_le_energy (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure s.U)) :
    ‖F‖ ^ 2 ≤ curvatureFactor s * s.tensorEnergy F := by
  have h := (s.tensor_integrable_and_bounds F).2.1
  have he : (s.densityLower / s.traceBound ^ 2) * ‖F‖ ^ 2 ≤ s.tensorEnergy F := h
  have hp := div_pos s.densityLower_pos (sq_pos_of_pos s.traceBound_pos)
  have hi := (le_div_iff₀ hp).mpr (show ‖F‖ ^ 2 * (s.densityLower / s.traceBound ^ 2) ≤ s.tensorEnergy F by
    simpa only [mul_comm] using he)
  calc
    _ ≤ s.tensorEnergy F / (s.densityLower / s.traceBound ^ 2) := hi
    _ = curvatureFactor s * s.tensorEnergy F := by
      rw [div_div_eq_mul_div]
      unfold curvatureFactor
      ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem energy_conjugate
    (S : Lp (MatrixFiber rank) 2 (domainMeasure s.U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure s.U))
    (hS : ∀ᵐ y ∂domainMeasure s.U, S y ∈ G.carrier) :
    s.tensorEnergy (TensorCurvatureTransfer.conjugate S F (hS.mono fun _ h => G.orthogonal _ h)) =
      s.tensorEnergy F := by
  apply integral_congr_ae
  filter_upwards [TensorCurvatureTransfer.conjugate_ae S F (hS.mono fun _ h => G.orthogonal _ h),hS]
    with y he hg
  change RiemannianChartVolume.density p y * tensorNormSq p y _ = _
  rw [he,tensorNormSq_action G y (S y) hg]
  rfl

end
end YangMillsUniqueness.Geometry.IntrinsicCurvatureGauge
