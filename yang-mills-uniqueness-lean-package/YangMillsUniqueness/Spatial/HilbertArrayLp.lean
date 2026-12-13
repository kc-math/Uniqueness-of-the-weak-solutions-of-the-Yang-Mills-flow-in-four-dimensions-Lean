import YangMillsUniqueness.Spatial.MatrixCoefficientProducts
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Finite Euclidean coefficient arrays in genuine Lp spaces

The fibre norm is the Euclidean sum norm. The construction assembles
actual Lp coefficient classes, identifies their representatives, and proves
the exact L2 sum-of-squares identity and a bound for every Lp norm.
-/

namespace YangMillsUniqueness.Spatial.HilbertArrayLp

noncomputable section
open MeasureTheory Filter WithLp
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {ι Ω V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Array (ι V : Type*) := PiLp 2 (fun _ : ι => V)

def single (i : ι) : V →L[ℝ] Array ι V :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => V)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : ι => V) i)

omit [Fintype ι] in
@[simp] theorem single_apply (i : ι) (v : V) : single i v = toLp 2 (Pi.single i v) := rfl

theorem norm_single_le (i : ι) : ‖single (V := V) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖PiLp.single (β := fun _ : ι => V) 2 i v‖ ≤ 1 * ‖v‖
  simp only [PiLp.norm_single, one_mul, le_refl]

variable (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]

def assemble (q : ι → Lp V p μ) : Lp (Array ι V) p μ :=
  (MemLp.of_eval_piLp (fun i => Lp.memLp (q i))).toLp (fun x => toLp 2 (fun i => q i x))

omit [DecidableEq ι] [NormedSpace ℝ V] [Fact (1 ≤ p)] in
theorem assemble_ae (q : ι → Lp V p μ) :
    assemble μ p q =ᵐ[μ] fun x => toLp 2 (fun i => q i x) :=
  MemLp.coeFn_toLp _

omit [Fintype ι] [NormedSpace ℝ V] in
theorem lp_sum_ae (s : Finset ι) (q : ι → Lp V p μ) :
    ((∑ i ∈ s, q i) : Lp V p μ) =ᵐ[μ] fun x => ∑ i ∈ s, q i x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero V p μ] with x hx
    exact hx
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (q i) (∑ j ∈ s, q j), ih] with x hx hy
    simp only [hx, Pi.add_apply, hy]

theorem assemble_eq_sum (q : ι → Lp V p μ) :
    assemble μ p q = ∑ i, (single i).compLpL p μ (q i) := by
  have he (i : ι) := (single (V := V) i).coeFn_compLpL (q i)
  apply Lp.ext
  filter_upwards [assemble_ae μ p q, lp_sum_ae μ p Finset.univ (fun i => (single i).compLpL p μ (q i)),
    ae_all_iff.mpr he] with x hx hsum hall
  rw [hx, hsum]
  apply PiLp.ext
  intro j
  have hproj : (∑ i, single i (q i x)) j = ∑ i, (single i (q i x)) j :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => V) j) _ _
  have hv : (∑ i, (single i).compLpL p μ (q i) x) = ∑ i, single i (q i x) :=
    Finset.sum_congr rfl fun i _ => hall i
  rw [hv, hproj]
  simp only [single_apply, PiLp.toLp_apply, Pi.single_apply]
  simp

theorem norm_assemble_le_sum (q : ι → Lp V p μ) : ‖assemble μ p q‖ ≤ ∑ i, ‖q i‖ := by
  rw [assemble_eq_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact ((single (V := V) i).norm_compLp_le (q i)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_single_le (V := V) i) (norm_nonneg (q i)))

omit [DecidableEq ι] in
theorem project_assemble (q : ι → Lp V p μ) (i : ι) :
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => V) i).compLpL p μ (assemble μ p q) = q i := by
  apply Lp.ext
  filter_upwards [(PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => V) i).coeFn_compLpL (assemble μ p q),
    assemble_ae μ p q] with x hx hy
  rw [hx, hy]
  rfl

theorem assemble_sub (q v : ι → Lp V p μ) :
    assemble μ p (fun i => q i - v i) = assemble μ p q - assemble μ p v := by
  simp only [assemble_eq_sum, map_sub, Finset.sum_sub_distrib]

variable [InnerProductSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem norm_sq_eq_integral (q : Lp V 2 μ) : ‖q‖ ^ 2 = ∫ x, ‖q x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

omit [DecidableEq ι] [NormedSpace ℝ V] in
/-- Exact Fubini identity in the Euclidean coefficient norm. -/
theorem norm_assemble_two_sq (q : ι → Lp V 2 μ) :
    ‖assemble μ 2 q‖ ^ 2 = ∑ i, ‖q i‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun x => ‖q i x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (q i) (q i)
  calc
    _ = ∫ x, ‖assemble μ 2 q x‖ ^ 2 ∂μ := norm_sq_eq_integral μ _
    _ = ∫ x, ∑ i, ‖q i x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [assemble_ae μ 2 q] with x hx
      simp only [hx, PiLp.norm_sq_eq_of_L2]
    _ = ∑ i, ∫ x, ‖q i x‖ ^ 2 ∂μ := integral_finsetSum _ (fun i _ => hi i)
    _ = _ := Finset.sum_congr rfl fun i _ => (norm_sq_eq_integral μ (q i)).symm

end
end YangMillsUniqueness.Spatial.HilbertArrayLp
