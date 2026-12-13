import YangMillsUniqueness.Geometry.BundleCotangentMetric
import YangMillsUniqueness.Geometry.FiniteHilbertEvaluation

/-!
# Explicit trace bounds for intrinsic one- and two-tensor energies

The inequalities hold for any coefficient Hilbert space, including the
zero space. Their constants depend only on the actual tangent Gram
matrix, not on the matrix rank or coefficient dimension.
-/

namespace YangMillsUniqueness.Geometry.FrameTraceComparison
noncomputable section
open Bundle Set Spatial.WeakCoulombAlignment
open BundleCotangentMetric FiniteHilbertEvaluation
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace Domain E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [∀ b, CompleteSpace (E b)] [FiberBundle Domain E]
  (e : Trivialization Domain (π Domain E)) [e.IsLinear ℝ]

def trace (b : B) : ℝ := ∑ i : Fin 4, BundleCoordinateGram.gram e b i i
def inverseTrace (b : B) : ℝ := ∑ i : Fin 4, (BundleCoordinateGram.gram e b)⁻¹ i i

omit [∀ b, CompleteSpace (E b)] in
theorem trace_eq (b : B) : trace e b = ∑ i : Fin 4, ‖BundleCoordinateGram.frame e b i‖ ^ 2 := by
  simp only [trace, BundleCoordinateGram.gram, Matrix.gram_apply, real_inner_self_eq_norm_sq]

theorem inverseTrace_eq {b : B} (hb : b ∈ e.baseSet) :
    inverseTrace e b = ∑ i : Fin 4, ‖riesz e b i‖ ^ 2 := by
  rw [inverseTrace, ← cometric_eq_inverse e hb]
  simp only [cometric, Matrix.gram_apply, real_inner_self_eq_norm_sq]

omit [∀ b, CompleteSpace (E b)] in
theorem trace_nonneg (b : B) : 0 ≤ trace e b := by
  rw [trace_eq]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem inverseTrace_nonneg {b : B} (hb : b ∈ e.baseSet) : 0 ≤ inverseTrace e b := by
  rw [inverseTrace_eq e hb]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem parseval_trace {b : B} (hb : b ∈ e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E b)) :
    ∑ a : Fin 4, ∑ i : Fin 4, ((e.continuousLinearMapAt ℝ b (u a)) i) ^ 2 = inverseTrace e b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => by simpa only [pow_two] using parseval_coform e hb u i i)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem one_upper {b : B} (hb : b ∈ e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E b)) (A : Fin 4 → V) :
    (∑ a : Fin 4, ‖form e b A (u a)‖ ^ 2) ≤ inverseTrace e b * (∑ i : Fin 4, ‖A i‖ ^ 2) := by
  calc
    _ ≤ ∑ a : Fin 4, (∑ i : Fin 4, ((e.continuousLinearMapAt ℝ b (u a)) i) ^ 2) * (∑ i : Fin 4, ‖A i‖ ^ 2) :=
      Finset.sum_le_sum (fun a _ => by
        simpa only [form_apply] using (norm_sum_smul_sq_le (fun i => (e.continuousLinearMapAt ℝ b (u a)) i) A))
    _ = _ := by rw [← Finset.sum_mul, parseval_trace e hb u]

omit [∀ b, CompleteSpace (E b)] in
theorem one_lower {b : B} (hb : b ∈ e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E b)) (A : Fin 4 → V) :
    (∑ i : Fin 4, ‖A i‖ ^ 2) ≤ trace e b * (∑ a : Fin 4, ‖form e b A (u a)‖ ^ 2) := by
  calc
    _ = ∑ i : Fin 4, ‖form e b A (BundleCoordinateGram.frame e b i)‖ ^ 2 := by
      simp only [form_on_frame e hb]
    _ ≤ ∑ i : Fin 4, ‖BundleCoordinateGram.frame e b i‖ ^ 2 * (∑ a : Fin 4, ‖form e b A (u a)‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => evaluation_sq_le u (form e b A) (BundleCoordinateGram.frame e b i))
    _ = _ := by rw [← Finset.sum_mul, trace_eq]

omit [∀ b, CompleteSpace (E b)] in
theorem tensor_on_frames {b : B} (hb : b ∈ e.baseSet) (F : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    tensor e b F (BundleCoordinateGram.frame e b i) (BundleCoordinateGram.frame e b j) = F i j := by
  rw [tensor_apply, form_on_frame e hb, form_on_frame e hb]

theorem tensor_upper {b : B} (hb : b ∈ e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E b)) (F : Fin 4 → Fin 4 → V) :
    (∑ a : Fin 4, ∑ d : Fin 4, ‖tensor e b F (u a) (u d)‖ ^ 2) ≤
      (inverseTrace e b) ^ 2 * (∑ i : Fin 4, ∑ j : Fin 4, ‖F i j‖ ^ 2) := by
  rw [Finset.sum_comm]
  simp_rw [tensor_apply]
  calc
    _ ≤ ∑ d : Fin 4, inverseTrace e b * (∑ i : Fin 4, ‖form e b (F i) (u d)‖ ^ 2) :=
      Finset.sum_le_sum (fun d _ => one_upper e hb u _)
    _ = inverseTrace e b * (∑ i : Fin 4, ∑ d : Fin 4, ‖form e b (F i) (u d)‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ inverseTrace e b * (∑ i : Fin 4, inverseTrace e b * (∑ j : Fin 4, ‖F i j‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => one_upper e hb u (F i))) (inverseTrace_nonneg e hb)
    _ = _ := by rw [← Finset.mul_sum]; ring

omit [∀ b, CompleteSpace (E b)] in
theorem tensor_lower {b : B} (hb : b ∈ e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E b)) (F : Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4, ‖F i j‖ ^ 2) ≤
      (trace e b) ^ 2 * (∑ a : Fin 4, ∑ d : Fin 4, ‖tensor e b F (u a) (u d)‖ ^ 2) := by
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ‖tensor e b F (BundleCoordinateGram.frame e b i) (BundleCoordinateGram.frame e b j)‖ ^ 2 := by
      simp only [tensor_on_frames e hb]
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,
        (‖BundleCoordinateGram.frame e b i‖ ^ 2 * ‖BundleCoordinateGram.frame e b j‖ ^ 2) *
          (∑ a : Fin 4, ∑ d : Fin 4, ‖tensor e b F (u a) (u d)‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        tensor_evaluation_sq_le u (tensor e b F) (BundleCoordinateGram.frame e b i) (BundleCoordinateGram.frame e b j)))
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, ← trace_eq]; ring

end
end YangMillsUniqueness.Geometry.FrameTraceComparison
