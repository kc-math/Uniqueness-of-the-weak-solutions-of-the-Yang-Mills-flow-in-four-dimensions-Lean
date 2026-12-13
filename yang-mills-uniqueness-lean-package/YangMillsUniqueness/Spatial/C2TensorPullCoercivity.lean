import YangMillsUniqueness.Spatial.C2ChartOneForm
import YangMillsUniqueness.Geometry.TwoFormPiolaAlgebra
import YangMillsUniqueness.Geometry.TangentMetricTransition

/-! A genuine inverse coefficient for the actual C2 two-form pullback.
The compact inverse norm is derived from the actual inverse chart. -/
namespace YangMillsUniqueness.Spatial.C2TensorPullCoercivity
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology BigOperators Matrix
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def array (L : Domain→L[ℝ] Domain) : Mat := fun i a=>(L (EuclideanSpace.single i 1)) a

theorem array_eq_matrix (L : Domain→L[ℝ] Domain) : array L=
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap).transpose := by
  ext i a
  simp only [array,Matrix.transpose_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr,ContinuousLinearMap.coe_coe]

theorem array_comp (L K : Domain→L[ℝ] Domain) : array (L.comp K)=array K*array L := by
  rw [array_eq_matrix,array_eq_matrix,array_eq_matrix]
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  change (LinearMap.toMatrix b b (L.toLinearMap.comp K.toLinearMap)).transpose=_
  rw [LinearMap.toMatrix_comp b b b,Matrix.transpose_mul]

@[simp] theorem array_id : array (ContinuousLinearMap.id ℝ Domain)=1 := by
  ext i a
  simp only [array,ContinuousLinearMap.id_apply,PiLp.single_apply,Matrix.one_apply]
  split_ifs <;> simp_all

theorem continuous_array : Continuous array := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro a
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4=>ℝ) a).continuous.comp
    (continuous_id.clm_apply continuous_const)

theorem principal_comp {rank : ℕ} (J K : Mat) (F : TensorFiber rank) :
    principal J (principal K F)=principal (J*K) F := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  have he := congrFun (congrFun
    (Geometry.TwoFormPiolaAlgebra.action_mul J K (fun a b=>F a b)) i) j
  simpa only [Geometry.TwoFormPiolaAlgebra.action_apply,principal_apply] using he.symm

@[simp] theorem principal_one {rank : ℕ} (F : TensorFiber rank) : principal (1 : Mat) F=F := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  have he := congrFun (congrFun (Geometry.TwoFormPiolaAlgebra.action_one (fun a b=>F a b)) i) j
  simpa only [Geometry.TwoFormPiolaAlgebra.action_apply,principal_apply] using he

variable (w : Window2)

def inverseArray (x : Domain) : Mat := array (fderiv ℝ w.chart.symm (w.chart x))

theorem inverseArray_mul {x : Domain} (hx : x∈w.chart.source) :
    inverseArray w x*(show Mat from jacobian w x)=1 := by
  have he := congrArg array (w.toWindow.inverse_derivative hx)
  change array ((fderiv ℝ w.chart.symm (w.chart x)).comp (fderiv ℝ w.chart x))=array (ContinuousLinearMap.id ℝ Domain) at he
  rw [array_comp,array_id] at he
  exact mul_eq_one_comm.mp he

theorem inverseArray_continuousOn : ContinuousOn (inverseArray w) w.chart.source := by
  have hc := w.inverse_smooth.continuousOn_fderiv_of_isOpen w.chart.open_target (by norm_num)
  exact continuous_array.comp_continuousOn
    (hc.comp w.chart.continuousOn (fun _ hx=>w.chart.map_source hx))

def inverseField {rank : ℕ} (x : Domain) : TensorFiber rank→L[ℝ] TensorFiber rank :=
  principalL (inverseArray w x)

theorem inverseField_continuousOn {rank : ℕ} :
    ContinuousOn (inverseField (rank := rank) w) w.chart.source :=
  continuous_principalL.comp_continuousOn (inverseArray_continuousOn w)

theorem inverseField_principal {rank : ℕ} {x : Domain} (hx : x∈w.chart.source) (F : TensorFiber rank) :
    inverseField w x (principalField w x F)=F := by
  change principal (inverseArray w x) (principal (jacobian w x) F)=F
  rw [principal_comp,inverseArray_mul w hx,principal_one]


variable {rank : ℕ} {μ : Measure Domain} (hμ : w.toWindow.targetMeasure≤μ)

def tensorPull : Lp (TensorFiber rank) 2 μ→L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.pullL w.toWindow (principalField w) (principalField_continuousOn w) hμ 2 (by norm_num)

def inverseMultiply : Lp (TensorFiber rank) 2 w.sourceMeasure→L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w.toWindow (inverseField w) (inverseField_continuousOn w) 2

def inverseBound : ℝ := CompactChartOperator.bound w.toWindow (inverseField (rank := rank) w)

theorem inverseBound_nonneg : 0 ≤ inverseBound (rank := rank) w :=
  CompactChartOperator.bound_nonneg _ _

theorem inverseMultiply_tensorPull (F : Lp (TensorFiber rank) 2 μ) :
    inverseMultiply w (tensorPull w hμ F)=NonlinearChartRestriction.pullFrom w.toWindow hμ 2 (by norm_num) F := by
  apply Lp.ext
  filter_upwards [CompactChartOperator.multiply_ae w.toWindow (inverseField w) (inverseField_continuousOn w) 2
      (tensorPull w hμ F),
    CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w) hμ 2 (by norm_num) F,
    NonlinearChartRestriction.pullFrom_ae w.toWindow hμ 2 (by norm_num) F,
    ae_restrict_mem w.open_patch.measurableSet] with x hi hp hraw hx
  change inverseMultiply w (tensorPull w hμ F) x=inverseField w x (tensorPull w hμ F x) at hi
  change tensorPull w hμ F x=principalField w x (F (NonlinearChartMeasure.point w.chart x)) at hp
  rw [hi,hp,hraw]
  exact inverseField_principal w (w.toWindow.patch_source hx) _

theorem push_inverse_tensorPull (F : Lp (TensorFiber rank) 2 μ) :
    NonlinearChartLp.push w.toWindow 2 (inverseMultiply w (tensorPull w hμ F))=
      NonlinearChartRestriction.restrictL hμ 2 F := by
  rw [inverseMultiply_tensorPull]
  change NonlinearChartLp.push w.toWindow 2
    (NonlinearChartLp.pull w.toWindow 2 (NonlinearChartRestriction.restrictL hμ 2 F))=_
  exact NonlinearChartLp.push_pull w.toWindow 2 _

theorem norm_inverseMultiply_le (F : Lp (TensorFiber rank) 2 w.sourceMeasure) :
    ‖inverseMultiply w F‖ ≤ inverseBound (rank := rank) w*‖F‖ :=
  CompactChartOperator.norm_multiply_le w.toWindow (inverseField w) (inverseField_continuousOn w) 2 F

/-- This controls the actual ORIGINAL IMAGE restriction. It does not
bound a whole original ball by an unsupported smaller overlap. -/
theorem norm_image_restriction_le (F : Lp (TensorFiber rank) 2 μ) :
    ‖NonlinearChartRestriction.restrictL hμ 2 F‖≤
      (NonlinearChartLp.pushBound w.toWindow 2*inverseBound (rank := rank) w)*‖tensorPull w hμ F‖ := by
  rw [←push_inverse_tensorPull w hμ F]
  have hp := NonlinearChartLp.norm_push_le w.toWindow 2 (by norm_num)
    (inverseMultiply w (tensorPull w hμ F))
  have hi := norm_inverseMultiply_le w (tensorPull w hμ F)
  have hc : 0 ≤ NonlinearChartLp.pushBound w.toWindow 2 := ENNReal.toReal_nonneg
  exact hp.trans ((mul_le_mul_of_nonneg_left hi hc).trans_eq (mul_assoc _ _ _).symm)

end
end YangMillsUniqueness.Spatial.C2TensorPullCoercivity
