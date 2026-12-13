import YangMillsUniqueness.Gauge.CoulombNodeRotation
import YangMillsUniqueness.Geometry.ClosedGroupMinimizingRotation

/-!
# Actual normalized successors among small Coulomb nodes

Compactness of the proper group supplies a genuine best constant for
the relative gauge. Right rotation by its transpose constructs a full
Coulomb node for which identity is optimal. Neither a minimizing node
nor transformed H1 regularity is supplied as a premise.
-/

namespace YangMillsUniqueness.Gauge.CoulombNodeNormalization
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment DiscreteRelativeGenerator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
local notation "μₓ" => domainMeasure (ball c r)
local instance finite_ball : IsFiniteMeasure μₓ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem exists_normalizing_rotation (_hr : 0<r) (R S : Node G c r) :
    ∃ Q, ∃ hQ : Q∈G.carrier, ∀ b∈G.carrier,
      (∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*(CoulombNodeRotation.rotate G S Q hQ).gauge.val x-1‖^2 ∂μₓ) ≤
        ∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*(CoulombNodeRotation.rotate G S Q hQ).gauge.val x-b‖^2 ∂μₓ := by
  obtain ⟨C,hC,hmin⟩ := ClosedGroupMinimizingRotation.exists_minimizer G
    (ClosedGroupLogarithmLp.memLp G R.gauge S.gauge.val)
  have hn := ClosedGroupMinimizingRotation.normalized_identity_minimum G hC hmin
  refine ⟨MatrixFiber.transpose C,G.transpose_mem hC,?_⟩
  intro b hb
  have he (d : MatrixFiber rank) :
      (∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*
        (CoulombNodeRotation.rotate G S (MatrixFiber.transpose C) (G.transpose_mem hC)).gauge.val x-d‖^2 ∂μₓ) =
      ∫ x, ‖(MatrixFiber.transpose (R.gauge.val x)*S.gauge.val x)*MatrixFiber.transpose C-d‖^2 ∂μₓ := by
    apply integral_congr_ae
    filter_upwards [CoulombNodeRotation.rotate_gauge_ae G S (MatrixFiber.transpose C) (G.transpose_mem hC)] with x hx
    rw [hx,mul_assoc]
  rw [he 1,he b]
  exact hn b hb

def rotation (hr : 0<r) (R S : Node G c r) : MatrixFiber rank :=
  Classical.choose (exists_normalizing_rotation hr R S)

theorem rotation_mem (hr : 0<r) (R S : Node G c r) : rotation hr R S∈G.carrier :=
  Classical.choose (Classical.choose_spec (exists_normalizing_rotation hr R S))

def normalize (hr : 0<r) (R S : Node G c r) : Node G c r :=
  CoulombNodeRotation.rotate G S (rotation hr R S) (rotation_mem hr R S)

@[simp] theorem normalize_physical (hr : 0<r) (R S : Node G c r) :
    (normalize hr R S).physical=S.physical := rfl

theorem normalize_gauge_ae (hr : 0<r) (R S : Node G c r) :
    (normalize hr R S).gauge.val =ᵐ[μₓ] fun x => S.gauge.val x*rotation hr R S :=
  CoulombNodeRotation.rotate_gauge_ae G S (rotation hr R S) (rotation_mem hr R S)

theorem normalize_four_norm (hr : 0<r) (R S : Node G c r) :
    ‖(normalize hr R S).connection.four‖=‖S.connection.four‖ :=
  CoulombNodeRotation.rotate_four_norm G S (rotation hr R S) (rotation_mem hr R S)

theorem normalize_curvature_conjugate (hr : 0<r) (R S : Node G c r)
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 μₓ)
    (hF : S.connection.curvature=TensorCurvatureTransfer.conjugate S.gauge.val F S.orthogonal.property) :
    (normalize hr R S).connection.curvature=TensorCurvatureTransfer.conjugate
      (normalize hr R S).gauge.val F (normalize hr R S).orthogonal.property :=
  CoulombNodeRotation.rotate_curvature_conjugate G S (rotation hr R S) (rotation_mem hr R S) F hF

theorem minimizing (hr : 0<r) (R S : Node G c r) : ∀ b∈G.carrier,
    (∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*(normalize hr R S).gauge.val x-1‖^2 ∂μₓ) ≤
      ∫ x, ‖MatrixFiber.transpose (R.gauge.val x)*(normalize hr R S).gauge.val x-b‖^2 ∂μₓ :=
  Classical.choose_spec (Classical.choose_spec (exists_normalizing_rotation hr R S))

end
end YangMillsUniqueness.Gauge.CoulombNodeNormalization
