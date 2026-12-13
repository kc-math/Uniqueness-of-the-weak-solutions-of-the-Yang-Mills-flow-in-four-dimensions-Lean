import YangMillsUniqueness.Geometry.MatrixRotationLp
import YangMillsUniqueness.Analysis.WeakTimeDerivative

/-!
# Spatial means in the actual group Lie algebra

The actual Bochner mean stays in the closed Lie subspace. Its pairing
with a constant Lie direction is exactly the spatial L2 velocity pairing
with the corresponding constant rotation. Finite basis tests therefore
force the whole mean to vanish; no claim that a finite group increment
is itself Lie-valued is used.
-/

namespace YangMillsUniqueness.Geometry.LieMean

noncomputable section
open MeasureTheory Filter Set Submodule
open scoped Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def mean : Lp (MatrixFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  WeakTimeDerivative.setIntegralL μ univ MeasurableSet.univ (measure_ne_top _ _)

theorem mean_apply (q : Lp (MatrixFiber rank) 2 μ) : mean q = ∫ x, q x ∂μ := by
  rw [mean, WeakTimeDerivative.setIntegralL_apply, Measure.restrict_univ]

theorem mean_mem_lie (G : ClosedMatrixGroup rank) (q : Lp (MatrixFiber rank) 2 μ)
    (hq : ∀ᵐ x ∂μ, q x ∈ G.lie) : mean q ∈ G.lie := by
  have hi : Integrable q μ := (Lp.memLp q).integrable (by norm_num)
  rw [mean_apply]
  apply starProjection_eq_self_iff.mp
  calc
    G.lie.starProjection (∫ x, q x ∂μ) = ∫ x, G.lie.starProjection (q x) ∂μ :=
      (G.lie.starProjection.integral_comp_comm hi).symm
    _ = ∫ x, q x ∂μ := integral_congr_ae (hq.mono (fun x hx => starProjection_eq_self_iff.mpr hx))

theorem inner_mean (q : Lp (MatrixFiber rank) 2 μ) (ξ : MatrixFiber rank) :
    inner ℝ (mean q) ξ = ∫ x, inner ℝ (q x) ξ ∂μ := by
  have hi : Integrable q μ := (Lp.memLp q).integrable (by norm_num)
  rw [mean_apply]
  calc
    inner ℝ (∫ x, q x ∂μ) ξ = inner ℝ ξ (∫ x, q x ∂μ) := real_inner_comm _ _
    _ = ∫ x, inner ℝ ξ (q x) ∂μ := ((innerSL ℝ ξ).integral_comp_comm hi).symm
    _ = _ := integral_congr_ae (Eventually.of_forall (fun x => real_inner_comm _ _))

theorem inner_mean_logarithm (q S V : Lp (MatrixFiber rank) 2 μ)
    (hq : q =ᵐ[μ] fun x => MatrixFiber.transpose (S x)*V x) (ξ : MatrixFiber rank) :
    inner ℝ (mean q) ξ = inner ℝ V (MatrixRotationLp.right ξ S) := by
  rw [inner_mean, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq, MatrixRotationLp.right_ae ξ S] with x hx hr
  rw [hx, hr]
  calc
    inner ℝ (MatrixFiber.transpose (S x)*V x) ξ = inner ℝ ξ (MatrixFiber.transpose (S x)*V x) := real_inner_comm _ _
    _ = inner ℝ (S x*ξ) (V x) := (MatrixFiber.inner_mul_left _ _ _).symm
    _ = _ := real_inner_comm _ _

theorem mean_eq_zero_of_basis {ι : Type*} [Fintype ι]
    (G : ClosedMatrixGroup rank) (B : Module.Basis ι ℝ G.lie)
    (q S V : Lp (MatrixFiber rank) 2 μ)
    (hLie : ∀ᵐ x ∂μ, q x ∈ G.lie)
    (hq : q =ᵐ[μ] fun x => MatrixFiber.transpose (S x)*V x)
    (horth : ∀ i, inner ℝ V (MatrixRotationLp.right (B i).val S) = 0) : mean q = 0 := by
  let m : G.lie := ⟨mean q, mean_mem_lie G q hLie⟩
  have hb (i : ι) : inner ℝ (mean q) (B i).val = 0 :=
    (inner_mean_logarithm q S V hq _).trans (horth i)
  have hm : (∑ i, B.repr m i • (B i).val) = mean q := by
    have h := congrArg (fun z : G.lie => (z : MatrixFiber rank)) (B.sum_repr m)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  have hz : inner ℝ (mean q) (mean q) = 0 := by
    nth_rw 2 [← hm]
    simp only [inner_sum, real_inner_smul_right, hb, mul_zero, Finset.sum_const_zero]
  exact inner_self_eq_zero.mp hz

end
end YangMillsUniqueness.Geometry.LieMean
