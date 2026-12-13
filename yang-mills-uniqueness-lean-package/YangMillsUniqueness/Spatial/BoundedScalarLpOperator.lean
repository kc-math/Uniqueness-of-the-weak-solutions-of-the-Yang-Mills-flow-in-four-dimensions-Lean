import YangMillsUniqueness.Spatial.HilbertArrayLp

/-! Multiplication by an actual measurable bounded scalar field on a
genuine Lp space. The operator and its norm bound are constructed from
the function's actual pointwise bound, for arbitrary underlying volume. -/

namespace YangMillsUniqueness.Spatial.BoundedScalarLpOperator
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Ω)

structure Data where
  value : Ω → ℝ
  measurable : AEStronglyMeasurable value μ
  bound : ℝ
  nonneg : 0≤bound
  bounded : ∀ᵐ x ∂μ,‖value x‖≤bound

variable {μ} (d : Data μ) (p : ℝ≥0∞) [Fact (1≤p)]

omit [Fact (1≤p)] in
theorem memLp (q : Lp V p μ) : MemLp (fun x => d.value x • q x) p μ := by
  apply ((Lp.memLp q).norm.const_mul d.bound).mono' (d.measurable.smul (Lp.aestronglyMeasurable q))
  filter_upwards [d.bounded] with x hx
  change ‖d.value x • q x‖ ≤ d.bound * ‖q x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def multiply (q : Lp V p μ) : Lp V p μ := (memLp d p q).toLp (fun x => d.value x • q x)

omit [Fact (1≤p)] in
theorem multiply_ae (q : Lp V p μ) : multiply d p q =ᵐ[μ] fun x => d.value x • q x :=
  MemLp.coeFn_toLp _

omit [Fact (1≤p)] in
theorem norm_multiply_le (q : Lp V p μ) : ‖multiply d p q‖≤d.bound*‖q‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae d p q,d.bounded] with x he hx
  rw [he,norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def linear : Lp V p μ →ₗ[ℝ] Lp V p μ where
  toFun := multiply d p
  map_add' q z := by
    apply Lp.ext
    filter_upwards [multiply_ae d p (q+z),multiply_ae d p q,multiply_ae d p z,
      Lp.coeFn_add q z,Lp.coeFn_add (multiply d p q) (multiply d p z)] with x hqz hq hz hi ho
    rw [hqz,ho,hi]
    change d.value x • (q x+z x)=multiply d p q x+multiply d p z x
    rw [smul_add,hq,hz]
  map_smul' a q := by
    apply Lp.ext
    filter_upwards [multiply_ae d p (a • q),multiply_ae d p q,
      Lp.coeFn_smul a q,Lp.coeFn_smul a (multiply d p q)] with x haq hq hi ho
    change multiply d p (a • q) x=(a • multiply d p q) x
    rw [haq,ho,hi]
    change d.value x • (a • q x)=a • multiply d p q x
    rw [hq,smul_comm]

def operator : Lp V p μ →L[ℝ] Lp V p μ := (linear d p).mkContinuous d.bound (norm_multiply_le d p)

theorem operator_ae (q : Lp V p μ) : operator d p q =ᵐ[μ] fun x => d.value x • q x := multiply_ae d p q

theorem norm_operator_le : ‖operator (V := V) d p‖≤d.bound :=
  ContinuousLinearMap.opNorm_le_bound _ d.nonneg (norm_multiply_le d p)

end
end YangMillsUniqueness.Spatial.BoundedScalarLpOperator
