import YangMillsUniqueness.Analysis.ClosedGroupLogarithmLp

/-!
# Linear and adjoint identities for actual logarithmic L2 multiplication

The inverse group field and the Hilbert adjoint are constructed explicitly.
These identities pass weak temporal velocities through strongly convergent
group-valued multipliers and identify the same limiting generator.
-/

namespace YangMillsUniqueness.ClosedGroupLogarithmCalculus

noncomputable section
open MeasureTheory Geometry Filter ClosedGroupLogarithmLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : ClosedMatrixGroup rank)

def inverse (Q : Value (μ := μ) G) : Value (μ := μ) G :=
  ⟨MatrixFiber.transposeL.compLpL 2 μ Q.val, by
    filter_upwards [MatrixFiber.transposeL.coeFn_compLpL (p := 2) (μ := μ) Q.val, Q.property] with x hx hQ
    rw [hx]
    exact G.transpose_mem hQ⟩

theorem inverse_ae (Q : Value (μ := μ) G) :
    (inverse G Q).val =ᵐ[μ] fun x => MatrixFiber.transpose (Q.val x) := MatrixFiber.transposeL.coeFn_compLpL Q.val

theorem continuous_inverse : Continuous (inverse (μ := μ) G) :=
  ((MatrixFiber.transposeL.compLpL 2 μ).continuous.comp continuous_subtype_val).subtype_mk _

theorem logarithm_add (Q : Value (μ := μ) G) (V W : Lp (MatrixFiber rank) 2 μ) :
    logarithm G Q (V+W) = logarithm G Q V+logarithm G Q W := by
  apply Lp.ext
  filter_upwards [logarithm_ae G Q (V+W), logarithm_ae G Q V, logarithm_ae G Q W,
    Lp.coeFn_add V W, Lp.coeFn_add (logarithm G Q V) (logarithm G Q W)] with x hs hv hw hi ho
  rw [hs, hi, ho]
  change MatrixFiber.transpose (Q.val x)*(V x+W x) = logarithm G Q V x+logarithm G Q W x
  rw [hv, hw]
  exact mul_add _ _ _

theorem logarithm_smul (Q : Value (μ := μ) G) (a : ℝ) (V : Lp (MatrixFiber rank) 2 μ) :
    logarithm G Q (a • V) = a • logarithm G Q V := by
  apply Lp.ext
  filter_upwards [logarithm_ae G Q (a • V), logarithm_ae G Q V,
    Lp.coeFn_smul a V, Lp.coeFn_smul a (logarithm G Q V)] with x hs hv hi ho
  rw [hs, hi, ho]
  change MatrixFiber.transpose (Q.val x)*(a • V x) = a • logarithm G Q V x
  rw [hv]
  exact mul_smul_comm _ _ _

theorem logarithm_zero (Q : Value (μ := μ) G) : logarithm G Q (0 : Lp (MatrixFiber rank) 2 μ) = 0 := by
  have h := logarithm_smul G Q 0 (0 : Lp (MatrixFiber rank) 2 μ)
  simpa only [zero_smul] using h

theorem inner_logarithm (Q : Value (μ := μ) G) (V W : Lp (MatrixFiber rank) 2 μ) :
    inner ℝ (logarithm G Q V) W = inner ℝ V (logarithm G (inverse G Q) W) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [logarithm_ae G Q V, logarithm_ae G (inverse G Q) W, inverse_ae G Q] with x hv hw hi
  rw [hv, hw, hi, MatrixFiber.transpose_transpose]
  simpa only [MatrixFiber.transpose_transpose] using MatrixFiber.inner_mul_left (MatrixFiber.transpose (Q.val x)) (V x) (W x)

end
end YangMillsUniqueness.ClosedGroupLogarithmCalculus
