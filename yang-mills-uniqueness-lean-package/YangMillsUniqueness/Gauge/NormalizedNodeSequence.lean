import YangMillsUniqueness.Gauge.CoulombNodeNormalization

/-!
# Actual recursively normalized Coulomb-node sequences

At each successor index the raw node is rotated by the constructed
constant minimizer relative to the preceding retained node. Nat.rec
preserves the prescribed initial node literally. Physical coefficients,
critical norms and actual curvature covariance are retained, while the
adjacent minimizing identities are conclusions of the construction.
-/

namespace YangMillsUniqueness.Gauge.NormalizedNodeSequence
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment DiscreteRelativeGenerator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}

def seq (hr : 0 < r) (rawP : ℕ → Node G c r) : ℕ → Node G c r :=
  Nat.rec (rawP 0) (fun j Q => CoulombNodeNormalization.normalize hr Q (rawP (j+1)))

@[simp] theorem seq_zero (hr : 0 < r) (rawP : ℕ → Node G c r) : seq hr rawP 0=rawP 0 := rfl

theorem seq_succ (hr : 0 < r) (rawP : ℕ → Node G c r) (j : ℕ) :
    seq hr rawP (j+1)=CoulombNodeNormalization.normalize hr (seq hr rawP j) (rawP (j+1)) := rfl

theorem seq_initial (hr : 0 < r) (rawP : ℕ → Node G c r) (P₀ : Node G c r) (h₀ : rawP 0=P₀) :
    seq hr rawP 0=P₀ := (seq_zero hr rawP).trans h₀

theorem seq_initial_gauge (hr : 0 < r) (rawP : ℕ → Node G c r)
    (S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) (h₀ : (rawP 0).gauge.val=S₀) :
    (seq hr rawP 0).gauge.val=S₀ := h₀

theorem seq_physical (hr : 0 < r) (rawP : ℕ → Node G c r) (j : ℕ) :
    (seq hr rawP j).physical=(rawP j).physical := by
  cases j with
  | zero => rfl
  | succ j => exact CoulombNodeNormalization.normalize_physical hr (seq hr rawP j) (rawP (j+1))

theorem seq_four_norm (hr : 0 < r) (rawP : ℕ → Node G c r) (j : ℕ) :
    ‖(seq hr rawP j).connection.four‖=‖(rawP j).connection.four‖ := by
  cases j with
  | zero => rfl
  | succ j => exact CoulombNodeNormalization.normalize_four_norm hr (seq hr rawP j) (rawP (j+1))

theorem seq_small (hr : 0 < r) (rawP : ℕ → Node G c r) {ρ : ℝ}
    (hsmall : ∀ j, ‖(rawP j).connection.four‖≤ρ) (j : ℕ) :
    ‖(seq hr rawP j).connection.four‖≤ρ := (seq_four_norm hr rawP j).trans_le (hsmall j)

theorem seq_covariance (hr : 0 < r) (rawP : ℕ → Node G c r)
    (F : ℕ → Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hcov : ∀ j, (rawP j).connection.curvature=
      TensorCurvatureTransfer.conjugate (rawP j).gauge.val (F j) (rawP j).orthogonal.property)
    (j : ℕ) : (seq hr rawP j).connection.curvature=
      TensorCurvatureTransfer.conjugate (seq hr rawP j).gauge.val (F j) (seq hr rawP j).orthogonal.property := by
  cases j with
  | zero => exact hcov 0
  | succ j =>
    exact CoulombNodeNormalization.normalize_curvature_conjugate hr (seq hr rawP j) (rawP (j+1))
      (F (j+1)) (hcov (j+1))

theorem seq_minimizing (hr : 0 < r) (rawP : ℕ → Node G c r) (j : ℕ) :
    ∀ b ∈ G.carrier,
      (∫ x, ‖MatrixFiber.transpose ((seq hr rawP j).gauge.val x)*(seq hr rawP (j+1)).gauge.val x-1‖^2
        ∂domainMeasure (ball c r)) ≤
      ∫ x, ‖MatrixFiber.transpose ((seq hr rawP j).gauge.val x)*(seq hr rawP (j+1)).gauge.val x-b‖^2
        ∂domainMeasure (ball c r) := by
  simpa only [seq_succ] using CoulombNodeNormalization.minimizing hr (seq hr rawP j) (rawP (j+1))

end
end YangMillsUniqueness.Gauge.NormalizedNodeSequence
