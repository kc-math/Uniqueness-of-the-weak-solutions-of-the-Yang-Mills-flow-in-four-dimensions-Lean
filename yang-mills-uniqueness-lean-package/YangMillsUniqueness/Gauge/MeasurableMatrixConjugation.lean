import YangMillsUniqueness.Spatial.OrthogonalLpAction
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-! Actual conjugation of matrix Lp classes by a measurable orthogonal
gauge, including the bounded exponent. Norm, essential bound, AE support
and proper-Lie membership are preserved for the same representatives. -/

namespace YangMillsUniqueness.Gauge.MeasurableMatrixConjugation
noncomputable section
open MeasureTheory Geometry Set Filter Spatial
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1400000
variable {rank : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  (S : Lp (MatrixFiber rank) 2 μ) (hS : ∀ᵐ x ∂μ, S x*MatrixFiber.transpose (S x)=1)

theorem norm_raw {Q : MatrixFiber rank} (hQ : Q*MatrixFiber.transpose Q=1) (v : MatrixFiber rank) :
    ‖MatrixFiber.transpose Q*v*Q‖ = ‖v‖ := by
  rw [norm_right_mul_orthogonal _ _ hQ,norm_left_mul_orthogonal]
  simpa only [MatrixFiber.transpose_transpose] using hQ

include hS in
theorem memLp {p : ℝ≥0∞} (q : Lp (MatrixFiber rank) p μ) :
    MemLp (fun x => MatrixFiber.transpose (S x)*q x*S x) p μ := by
  have hm := ((MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable S)).mul
    (Lp.aestronglyMeasurable q)).mul (Lp.aestronglyMeasurable S)
  apply (Lp.memLp q).congr_norm hm
  filter_upwards [hS] with x hx
  exact (norm_raw hx (q x)).symm

def action {p : ℝ≥0∞} (q : Lp (MatrixFiber rank) p μ) : Lp (MatrixFiber rank) p μ :=
  (memLp S hS q).toLp (fun x => MatrixFiber.transpose (S x)*q x*S x)

theorem action_ae {p : ℝ≥0∞} (q : Lp (MatrixFiber rank) p μ) :
    action S hS q =ᵐ[μ] fun x => MatrixFiber.transpose (S x)*q x*S x := MemLp.coeFn_toLp _

theorem norm_action {p : ℝ≥0∞} (q : Lp (MatrixFiber rank) p μ) : ‖action S hS q‖ = ‖q‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [action_ae S hS q,hS] with x he ho
  rw [he,norm_raw ho]

theorem bound {p : ℝ≥0∞} (q : Lp (MatrixFiber rank) p μ) {C : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ C) : ∀ᵐ x ∂μ, ‖action S hS q x‖ ≤ C := by
  filter_upwards [action_ae S hS q,hS,hb] with x he ho hx
  rwa [he,norm_raw ho]

theorem support {p : ℝ≥0∞} (q : Lp (MatrixFiber rank) p μ) {K : Set X}
    (hs : ∀ᵐ x ∂μ, x ∉ K → q x=0) : ∀ᵐ x ∂μ, x ∉ K → action S hS q x=0 := by
  filter_upwards [action_ae S hS q,hs] with x he hx
  intro hxK
  rw [he,hx hxK,mul_zero,zero_mul]

theorem lie_mem (G : ClosedMatrixGroup rank) {p : ℝ≥0∞} (q : Lp (MatrixFiber rank) p μ)
    (hG : ∀ᵐ x ∂μ, S x ∈ G.carrier) (hq : ∀ᵐ x ∂μ, q x ∈ G.lie) :
    ∀ᵐ x ∂μ, action S hS q x ∈ G.lie := by
  filter_upwards [action_ae S hS q,hG,hq] with x he hg hx
  rw [he]
  simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose] using
    G.conjugate_mem (G.transpose_mem hg) hx

end
end YangMillsUniqueness.Gauge.MeasurableMatrixConjugation
