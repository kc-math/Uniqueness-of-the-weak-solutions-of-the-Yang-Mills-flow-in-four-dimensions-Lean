import YangMillsUniqueness.Geometry.MatrixExponential
import YangMillsUniqueness.Gauge.ForcedMatrixEstimate

/-!
# The compact orthogonal target and its actual exponential directions

Closedness, compactness, multiplication and identity membership are proved
for real Frobenius matrices. Transpose is transported through the actual
convergent exponential series, proving that every skew matrix generates
a target-valued one-parameter group.
-/

namespace YangMillsUniqueness.Geometry.OrthogonalTarget

noncomputable section
open Set Metric
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ}

def carrier (rank : ℕ) : Set (MatrixFiber rank) := {Q | Q * MatrixFiber.transpose Q = 1}

theorem mem_iff (Q : MatrixFiber rank) : Q ∈ carrier rank ↔ Q * MatrixFiber.transpose Q = 1 := Iff.rfl

theorem one_mem : (1 : MatrixFiber rank) ∈ carrier rank := by
  simp only [carrier, mem_ofPred_eq, MatrixFiber.transpose_one, mul_one]

theorem mul_mem {Q R : MatrixFiber rank} (hQ : Q ∈ carrier rank) (hR : R ∈ carrier rank) :
    Q * R ∈ carrier rank := by
  change Q * MatrixFiber.transpose Q = 1 at hQ
  change R * MatrixFiber.transpose R = 1 at hR
  change Q * R * MatrixFiber.transpose (Q * R) = 1
  rw [MatrixFiber.transpose_mul, mul_assoc, ← mul_assoc R, hR, one_mul, hQ]

theorem isClosed_carrier : IsClosed (carrier rank) :=
  isClosed_eq (continuous_id.mul MatrixFiber.transposeL.continuous) continuous_const

theorem norm_eq_norm_one {Q : MatrixFiber rank} (hQ : Q ∈ carrier rank) : ‖Q‖ = ‖(1 : MatrixFiber rank)‖ := by
  simpa only [one_mul] using Gauge.norm_right_mul_orthogonal 1 Q hQ

theorem isCompact_carrier : IsCompact (carrier rank) := by
  apply isCompact_iff_isClosed_bounded.mpr
  exact ⟨isClosed_carrier, isBounded_iff_forall_norm_le.mpr
    ⟨‖(1 : MatrixFiber rank)‖, fun _ hQ => (norm_eq_norm_one hQ).le⟩⟩

theorem transpose_smul (s : ℝ) (V : MatrixFiber rank) :
    MatrixFiber.transpose (s • V) = s • MatrixFiber.transpose V := MatrixFiber.transposeL.map_smul s V

theorem transpose_pow (V : MatrixFiber rank) (n : ℕ) :
    MatrixFiber.transpose (V ^ n) = MatrixFiber.transpose V ^ n := by
  induction n with
  | zero => simp only [pow_zero, MatrixFiber.transpose_one]
  | succ n ih => rw [pow_succ, MatrixFiber.transpose_mul, ih, ← pow_succ']

theorem transpose_exp (V : MatrixFiber rank) :
    MatrixFiber.transpose (NormedSpace.exp V) = NormedSpace.exp (MatrixFiber.transpose V) := by
  simp only [NormedSpace.exp_eq_tsum ℝ]
  change MatrixFiber.transposeL (∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ • V ^ n) = _
  rw [MatrixFiber.transposeL.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) V)]
  apply tsum_congr
  intro n
  simp only [MatrixFiber.transposeL_apply, transpose_smul, transpose_pow]

theorem exp_mem_of_skew {V : MatrixFiber rank} (hV : MatrixFiber.transpose V = -V) :
    NormedSpace.exp V ∈ carrier rank := by
  change NormedSpace.exp V * MatrixFiber.transpose (NormedSpace.exp V) = 1
  rw [transpose_exp, hV]
  have he := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (Commute.refl V).neg_right
    (show V ∈ Metric.eball (0 : MatrixFiber rank) (NormedSpace.expSeries ℝ (MatrixFiber rank)).radius by
      rw [NormedSpace.expSeries_radius_eq_top ℝ (MatrixFiber rank)]
      exact edist_lt_top _ _)
    (show -V ∈ Metric.eball (0 : MatrixFiber rank) (NormedSpace.expSeries ℝ (MatrixFiber rank)).radius by
      rw [NormedSpace.expSeries_radius_eq_top ℝ (MatrixFiber rank)]
      exact edist_lt_top _ _)
  simpa only [add_neg_cancel, NormedSpace.exp_zero] using he.symm

theorem exp_smul_mem_of_skew {V : MatrixFiber rank} (hV : MatrixFiber.transpose V = -V) (s : ℝ) :
    NormedSpace.exp (s • V) ∈ carrier rank := by
  apply exp_mem_of_skew
  rw [transpose_smul, hV, smul_neg]

/-- The actual real subspace of skew Frobenius matrices. -/
def skewSpace (rank : ℕ) : Submodule ℝ (MatrixFiber rank) :=
  LinearMap.ker (ContinuousLinearMap.id ℝ (MatrixFiber rank) + MatrixFiber.transposeL).toLinearMap

theorem mem_skewSpace_iff (V : MatrixFiber rank) :
    V ∈ skewSpace rank ↔ MatrixFiber.transpose V = -V := by
  change V + MatrixFiber.transpose V = 0 ↔ MatrixFiber.transpose V = -V
  rw [eq_neg_iff_add_eq_zero, add_comm]

theorem exp_smul_mem {V : MatrixFiber rank} (hV : V ∈ skewSpace rank) (s : ℝ) :
    NormedSpace.exp (s • V) ∈ carrier rank := exp_smul_mem_of_skew ((mem_skewSpace_iff V).mp hV) s

end
end YangMillsUniqueness.Geometry.OrthogonalTarget
