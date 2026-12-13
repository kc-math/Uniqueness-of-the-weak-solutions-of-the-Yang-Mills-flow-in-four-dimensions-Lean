import YangMillsUniqueness.Spatial.NativeCurvatureDualPairing
import YangMillsUniqueness.Spatial.SmoothBallMultiplier
import YangMillsUniqueness.Spatial.BumpScalarProductData

/-! Actual native coefficient injections and projections, with genuine
Lp representatives and norm contractions. Only values are extended or
assembled; no weak derivative is zero-extended. -/
namespace YangMillsUniqueness.Spatial.NativeCoefficientOperators
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ)
local notation "μ" => domainMeasure (ball b r)

def inject (i : Fin 4) : Lp (MatrixFiber rank) 2 μ →L[ℝ] NativeOne rank b r :=
  (HilbertArrayLp.single (V := MatrixFiber rank) i).compLpL 2 μ

theorem inject_ae (i : Fin 4) (q : Lp (MatrixFiber rank) 2 μ) : inject b r i q =ᵐ[μ]
    fun x => HilbertArrayLp.single (V := MatrixFiber rank) i (q x) := (HilbertArrayLp.single (V := MatrixFiber rank) i).coeFn_compLpL q

theorem norm_inject_le (i : Fin 4) (q : Lp (MatrixFiber rank) 2 μ) : ‖inject b r i q‖≤‖q‖ :=
  ((HilbertArrayLp.single (V := MatrixFiber rank) i).norm_compLp_le q).trans
    ((mul_le_mul_of_nonneg_right (HilbertArrayLp.norm_single_le (V := MatrixFiber rank) i) (norm_nonneg q)).trans_eq (one_mul _))

def project (i : Fin 4) : NativeOne rank b r →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
  CurvatureScalarTestForms.coefficient b r i

theorem project_ae (i : Fin 4) (q : NativeOne rank b r) : project b r i q =ᵐ[μ] fun x => q x i :=
  CurvatureScalarTestForms.coefficient_ae b r i q

theorem norm_project_le (i : Fin 4) (q : NativeOne rank b r) : ‖project b r i q‖≤‖q‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [project_ae b r i q] with x he
  rw [he]
  exact PiLp.norm_apply_le (q x) i

theorem norm_cutoff_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Domain} (χ : ContDiffBump a) (q : Lp V 2 μ) :
    ‖SmoothBallMultiplier.multiply b r χ χ.continuous q‖≤‖q‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [SmoothBallMultiplier.multiply_ae b r χ χ.continuous q] with x he
  rw [he,norm_smul]
  exact (mul_le_mul_of_nonneg_right (BumpScalarProductData.scalar_le χ x) (norm_nonneg _)).trans_eq (one_mul _)

end
end YangMillsUniqueness.Spatial.NativeCoefficientOperators
