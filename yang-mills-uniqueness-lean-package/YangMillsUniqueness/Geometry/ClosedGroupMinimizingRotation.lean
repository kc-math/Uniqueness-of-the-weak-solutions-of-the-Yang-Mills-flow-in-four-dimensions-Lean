import YangMillsUniqueness.Geometry.MatrixRotationLp

/-!
# Constructed minimizing constant rotations for closed matrix groups

Compactness gives an actual constant minimizer for every finite spatial
measure, including zero volume. Right normalization by that constant
makes identity optimal for the normalized relative gauge. Applied to two
actual group-valued L2 fields, it constructs the normalized next field
and the exact node optimality used in the mean-zero temporal limit.
-/

namespace YangMillsUniqueness.Geometry.ClosedGroupMinimizingRotation

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem exists_minimizer (G : ClosedMatrixGroup rank) {q : Ω → MatrixFiber rank} (hq : MemLp q 2 μ) :
    ∃ c ∈ G.carrier, ∀ b ∈ G.carrier,
      (∫ x, ‖q x-c‖^2 ∂μ) ≤ ∫ x, ‖q x-b‖^2 ∂μ := by
  by_cases hμ : μ = 0
  · exact ⟨1, G.one_mem, fun _ _ => by simp only [hμ, integral_zero_measure, le_refl]⟩
  letI : NeZero μ := ⟨hμ⟩
  let ν : Measure Ω := (μ univ)⁻¹ • μ
  have hmt : μ univ ≠ ∞ := measure_ne_top _ _
  have hm0 : μ univ ≠ 0 := NeZero.ne _
  have hinv0 : (μ univ)⁻¹ ≠ 0 := by simp only [ne_eq, ENNReal.inv_eq_zero, hmt, not_false_eq_true]
  have hinvt : (μ univ)⁻¹ ≠ ∞ := by simpa only [ne_eq, ENNReal.inv_eq_top] using hm0
  have hνq : MemLp q 2 ν := hq.smul_measure hinvt
  obtain ⟨c, hc, hnearest⟩ := G.isCompact_carrier.exists_isMinOn ⟨1, G.one_mem⟩
    (((continuous_const.sub continuous_id).norm.pow 2).continuousOn :
      ContinuousOn (fun c : MatrixFiber rank => ‖MinimizingRotation.mean ν q-c‖^2) G.carrier)
  refine ⟨c, hc, ?_⟩
  intro b hb
  have hν : (∫ x, ‖q x-c‖^2 ∂ν) ≤ ∫ x, ‖q x-b‖^2 ∂ν := by
    change MinimizingRotation.error ν q c ≤ MinimizingRotation.error ν q b
    rw [MinimizingRotation.variance_decomposition ν hνq c, MinimizingRotation.variance_decomposition ν hνq b]
    exact add_le_add_right (hnearest hb) _
  simp only [ν, integral_smul_measure, smul_eq_mul] at hν
  exact (mul_le_mul_iff_right₀ (ENNReal.toReal_pos hinv0 hinvt)).mp hν

omit [IsFiniteMeasure μ] in
theorem normalized_identity_minimum (G : ClosedMatrixGroup rank) {q : Ω → MatrixFiber rank}
    {c : MatrixFiber rank} (hc : c ∈ G.carrier)
    (hmin : ∀ b ∈ G.carrier, (∫ x, ‖q x-c‖^2 ∂μ) ≤ ∫ x, ‖q x-b‖^2 ∂μ) :
    ∀ b ∈ G.carrier,
      (∫ x, ‖q x*MatrixFiber.transpose c-1‖^2 ∂μ) ≤ ∫ x, ‖q x*MatrixFiber.transpose c-b‖^2 ∂μ := by
  intro b hb
  have he (d : MatrixFiber rank) (x : Ω) :
      ‖q x*MatrixFiber.transpose c-d‖ = ‖q x-d*c‖ := by
    have hpoly : q x*MatrixFiber.transpose c-d = (q x-d*c)*MatrixFiber.transpose c := by
      rw [sub_mul, mul_assoc, G.orthogonal _ hc, mul_one]
    rw [hpoly]
    exact Gauge.norm_right_mul_orthogonal _ _ (G.left_inverse hc)
  calc
    (∫ x, ‖q x*MatrixFiber.transpose c-1‖^2 ∂μ) = ∫ x, ‖q x-c‖^2 ∂μ := by simp only [he, one_mul]
    _ ≤ ∫ x, ‖q x-b*c‖^2 ∂μ := hmin (b*c) (G.mul_mem hb hc)
    _ = _ := (integral_congr_ae (Eventually.of_forall (fun x => congrArg (fun z : ℝ => z^2) (he b x)))).symm

theorem exists_normalized_next (G : ClosedMatrixGroup rank)
    (Q R : ClosedGroupLogarithmLp.Value (μ := μ) G) :
    ∃ R' : ClosedGroupLogarithmLp.Value (μ := μ) G, ∃ c ∈ G.carrier,
      R'.val = MatrixRotationLp.right (MatrixFiber.transpose c) R.val ∧
      ∀ b ∈ G.carrier,
        (∫ x, ‖MatrixFiber.transpose (Q.val x)*R'.val x-1‖^2 ∂μ) ≤
          ∫ x, ‖MatrixFiber.transpose (Q.val x)*R'.val x-b‖^2 ∂μ := by
  obtain ⟨c, hc, hmin⟩ := exists_minimizer G (ClosedGroupLogarithmLp.memLp G Q R.val)
  let V := MatrixRotationLp.right (MatrixFiber.transpose c) R.val
  have hV : ∀ᵐ x ∂μ, V x ∈ G.carrier := by
    filter_upwards [MatrixRotationLp.right_ae (MatrixFiber.transpose c) R.val, R.property] with x hx hR
    rw [hx]
    exact G.mul_mem hR (G.transpose_mem hc)
  refine ⟨⟨V, hV⟩, c, hc, rfl, ?_⟩
  have hn := normalized_identity_minimum G hc hmin
  intro b hb
  have he (d : MatrixFiber rank) :
      (∫ x, ‖MatrixFiber.transpose (Q.val x)*V x-d‖^2 ∂μ) =
        ∫ x, ‖(MatrixFiber.transpose (Q.val x)*R.val x)*MatrixFiber.transpose c-d‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [MatrixRotationLp.right_ae (MatrixFiber.transpose c) R.val] with x hx
    rw [hx, mul_assoc]
  rw [he 1, he b]
  exact hn b hb

end
end YangMillsUniqueness.Geometry.ClosedGroupMinimizingRotation
