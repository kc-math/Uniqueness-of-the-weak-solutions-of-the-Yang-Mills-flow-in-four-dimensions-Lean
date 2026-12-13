import YangMillsUniqueness.Spatial.GlobalSmoothScalarProduct
import YangMillsUniqueness.Spatial.SupportedGlobalSobolevGraph

/-! Actual bounded smooth scalar multiplication on the complete global
H1 graph. The actual differentiated scalar term is retained. -/

namespace YangMillsUniqueness.Spatial.GlobalSobolevScalarOperator
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment GlobalWeakGradientLimit
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (d : GlobalSmoothScalarProduct.Data)

def valueL : GlobalSobolevGraph.Space rank →L[ℝ] GlobalSobolevGraph.Value rank :=
  (GlobalSmoothScalarProduct.value d).comp GlobalSobolevGraph.value

def gradientL : GlobalSobolevGraph.Space rank →L[ℝ] GlobalSobolevGraph.Gradient rank :=
  ∑ i : Fin 4,((HilbertArrayLp.single i).compLpL 2 (volume : Measure Domain)).comp
    ((BoundedScalarLpOperator.operator (d.derivative i) 2).comp GlobalSobolevGraph.value+
      (GlobalSmoothScalarProduct.value d).comp ((projection i).comp GlobalSobolevGraph.gradient))

theorem gradientL_eq (z : GlobalSobolevGraph.Space rank) : gradientL d z=
    GlobalSmoothScalarProduct.gradient d (GlobalSobolevGraph.value z) (GlobalSobolevGraph.gradient z) := by
  rw [GlobalSmoothScalarProduct.gradient,HilbertArrayLp.assemble_eq_sum]
  simp only [gradientL,sum_apply,ContinuousLinearMap.comp_apply,add_apply,map_add]

def path (z : GlobalSobolevGraph.Space rank) : GlobalSobolevGraph.Space rank :=
  GlobalSobolevGraph.ofWeakGradient (valueL d z) (gradientL d z) (by
    rw [gradientL_eq]
    exact GlobalSmoothScalarProduct.weakGradient d _ _ (GlobalSobolevGraph.weak_gradient z))

private theorem graph_ext {z w : GlobalSobolevGraph.Space rank}
    (hv : GlobalSobolevGraph.value z=GlobalSobolevGraph.value w)
    (hD : GlobalSobolevGraph.gradient z=GlobalSobolevGraph.gradient w) : z=w := by
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (GlobalSobolevGraph.Value rank) (GlobalSobolevGraph.Gradient rank)).injective
  exact Prod.ext hv hD

def linear : GlobalSobolevGraph.Space rank →ₗ[ℝ] GlobalSobolevGraph.Space rank where
  toFun := path d
  map_add' z w := graph_ext ((valueL d).map_add z w) ((gradientL d).map_add z w)
  map_smul' a z := graph_ext ((valueL d).map_smul a z) ((gradientL d).map_smul a z)

theorem norm_path_le (z : GlobalSobolevGraph.Space rank) : ‖path d z‖≤
    (‖valueL (rank := rank) d‖+‖gradientL (rank := rank) d‖)*‖z‖ := by
  have hs := GlobalSobolevGraph.norm_sq (path d z)
  have hsum : ‖path d z‖≤‖valueL d z‖+‖gradientL d z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    change ‖path d z‖^2≤(‖valueL d z‖+‖gradientL d z‖)^2
    change ‖path d z‖^2=‖valueL d z‖^2+‖gradientL d z‖^2 at hs
    nlinarith [mul_nonneg (norm_nonneg (valueL d z)) (norm_nonneg (gradientL d z))]
  exact hsum.trans ((add_le_add ((valueL d).le_opNorm z) ((gradientL d).le_opNorm z)).trans_eq (add_mul _ _ _).symm)

def operator : GlobalSobolevGraph.Space rank →L[ℝ] GlobalSobolevGraph.Space rank :=
  (linear d).mkContinuous (‖valueL (rank := rank) d‖+‖gradientL (rank := rank) d‖) (norm_path_le d)

theorem value_ae (z : GlobalSobolevGraph.Space rank) : GlobalSobolevGraph.value (operator d z) =ᵐ[volume]
    fun x => d.scalar.value x • GlobalSobolevGraph.value z x := GlobalSmoothScalarProduct.value_ae d _

theorem gradient_ae (z : GlobalSobolevGraph.Space rank) : GlobalSobolevGraph.gradient (operator d z) =ᵐ[volume]
    WeakCutoff.cutoffGradient d.scalar.value (GlobalSobolevGraph.value z) (GlobalSobolevGraph.gradient z) := by
  change gradientL d z =ᵐ[volume] _
  rw [gradientL_eq]
  exact GlobalSmoothScalarProduct.gradient_ae d _ _

theorem inner_value (q : GlobalSobolevGraph.Value rank) (z : GlobalSobolevGraph.Space rank) :
    inner ℝ q (GlobalSobolevGraph.value (operator d z))=
      inner ℝ (GlobalSmoothScalarProduct.value d q) (GlobalSobolevGraph.value z) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae d z,GlobalSmoothScalarProduct.value_ae d q] with x hz hq
  rw [hz,hq,real_inner_smul_right,real_inner_smul_left]

theorem norm_operator_le : ‖operator (rank := rank) d‖≤‖valueL (rank := rank) d‖+‖gradientL (rank := rank) d‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_path_le d)

variable (b : Domain) (r : ℝ) (hs : tsupport d.scalar.value⊆Metric.closedBall b r)

def supportedOperator : GlobalSobolevGraph.Space rank →L[ℝ] SupportedGlobalSobolevGraph.Space (rank := rank) b r :=
  (operator d).codRestrict (SupportedGlobalSobolevGraph.space b r) (fun z => by
    apply (SupportedGlobalSobolevGraph.mem_space_iff b r (operator d z)).mpr
    filter_upwards [value_ae d z] with x hx
    intro hn
    rw [hx,image_eq_zero_of_notMem_tsupport (fun ht => hn (hs ht)),zero_smul])

theorem supportedOperator_coe (z : GlobalSobolevGraph.Space rank) :
    SupportedGlobalSobolevGraph.inclusion b r (supportedOperator d b r hs z)=operator d z := rfl

def dualLocalization : StrongDual ℝ (SupportedGlobalSobolevGraph.Space (rank := rank) b r) →L[ℝ]
    StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  (ContinuousLinearMap.compL ℝ (GlobalSobolevGraph.Space rank)
    (SupportedGlobalSobolevGraph.Space (rank := rank) b r) ℝ).flip (supportedOperator d b r hs)

theorem dualLocalization_apply (L : StrongDual ℝ (SupportedGlobalSobolevGraph.Space (rank := rank) b r))
    (z : GlobalSobolevGraph.Space rank) : dualLocalization (rank := rank) d b r hs L z=L (supportedOperator d b r hs z) := rfl

theorem norm_dualLocalization_apply_le (L : StrongDual ℝ (SupportedGlobalSobolevGraph.Space (rank := rank) b r)) :
    ‖dualLocalization (rank := rank) d b r hs L‖≤‖supportedOperator (rank := rank) d b r hs‖*‖L‖ :=
  (L.opNorm_comp_le (supportedOperator d b r hs)).trans_eq (mul_comm _ _)

theorem norm_dualLocalization_le : ‖dualLocalization (rank := rank) d b r hs‖≤‖supportedOperator (rank := rank) d b r hs‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_dualLocalization_apply_le d b r hs)

end
end YangMillsUniqueness.Spatial.GlobalSobolevScalarOperator
