import YangMillsUniqueness.Spatial.C2TensorPullCoercivity
import YangMillsUniqueness.Spatial.CompactChartOperatorEvaluation

/-! A genuine compact inverse for the actual three-covector chart action.
Slots are (curvature i, curvature k, derivative j); every ordered slot is
retained. Recovery concerns only the ORIGINAL chart image. -/
namespace YangMillsUniqueness.Spatial.C2ThreeTensorImageInverse
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev Fiber (rank : ℕ) := PiLp 2 (fun _ : Fin 4=>TensorFiber rank)
abbrev Mat := C2TensorPullCoercivity.Mat
variable {rank : ℕ}

def action (J : Mat) (C : Fiber rank) : Fiber rank :=
  WithLp.toLp 2 (fun i : Fin 4 => ∑ a : Fin 4,J i a • principalL J (C a))

@[simp] theorem action_apply (J : Mat) (C : Fiber rank) (i : Fin 4) :
    action J C i=∑ a : Fin 4,J i a • principalL J (C a) := rfl

private def actionLinear (J : Mat) : Fiber rank→ₗ[ℝ] Fiber rank where
  toFun := action J
  map_add' C D := by
    apply PiLp.ext
    intro i
    simp only [action_apply,PiLp.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' s C := by
    apply PiLp.ext
    intro i
    simp only [action_apply,PiLp.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl (fun a _ => smul_comm _ _ _)

def actionL (J : Mat) : Fiber rank→L[ℝ] Fiber rank := (actionLinear J).toContinuousLinearMap

@[simp] theorem actionL_apply (J : Mat) (C : Fiber rank) : actionL J C=action J C := rfl

theorem continuous_actionL : Continuous (actionL (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro C
  change Continuous (fun J : Mat => action J C)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4=>TensorFiber rank)).comp
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro a _
  exact ((continuous_apply a).comp (continuous_apply i)).smul
    (continuous_principalL.clm_apply continuous_const)

theorem principalL_comp (J K : Mat) (F : TensorFiber rank) :
    principalL J (principalL K F)=principalL (J*K) F :=
  C2TensorPullCoercivity.principal_comp J K F

theorem principalL_one (F : TensorFiber rank) : principalL (1 : Mat) F=F :=
  C2TensorPullCoercivity.principal_one F

theorem action_comp (J K : Mat) (C : Fiber rank) : action J (action K C)=action (J*K) C := by
  apply PiLp.ext
  intro i
  simp only [action_apply,map_sum,map_smul,Finset.smul_sum,smul_smul,principalL_comp]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply,Finset.sum_smul]

theorem action_one (C : Fiber rank) : action (1 : Mat) C=C := by
  apply PiLp.ext
  intro i
  simp only [action_apply,principalL_one,Matrix.one_apply]
  simp

theorem action_explicit (J : Mat) (C : Fiber rank) (i k j : Fin 4) :
    action J C i k j=∑ a : Fin 4,∑ b : Fin 4,∑ d : Fin 4,
      (J i a*J k b*J j d) • C a b d := by
  rw [action_apply]
  have he : (∑ a : Fin 4,J i a • principalL J (C a)) k j=
      ∑ a : Fin 4,(J i a • principalL J (C a)) k j :=
    map_sum ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4=>MatrixFiber rank) j).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4=>CoefficientFiber rank) k))
      (fun a : Fin 4=>J i a • principalL J (C a)) Finset.univ
  rw [he]
  change (∑ a : Fin 4,J i a • (∑ b : Fin 4,∑ d : Fin 4,
    (J k b*J j d) • C a b d))=_
  simp only [Finset.smul_sum,smul_smul,mul_assoc]

variable (w : Window2)

def principalField (x : Domain) : Fiber rank→L[ℝ] Fiber rank := actionL (jacobian w x)
def inverseField (x : Domain) : Fiber rank→L[ℝ] Fiber rank := actionL (C2TensorPullCoercivity.inverseArray w x)

theorem principalField_continuousOn : ContinuousOn (principalField (rank := rank) w) w.chart.source :=
  continuous_actionL.comp_continuousOn (jacobian_continuousOn w)

theorem inverseField_continuousOn : ContinuousOn (inverseField (rank := rank) w) w.chart.source :=
  continuous_actionL.comp_continuousOn (C2TensorPullCoercivity.inverseArray_continuousOn w)

theorem inverseField_principal {x : Domain} (hx : x∈w.chart.source) (C : Fiber rank) :
    inverseField w x (principalField w x C)=C := by
  change action (C2TensorPullCoercivity.inverseArray w x) (action (jacobian w x) C)=C
  rw [action_comp,C2TensorPullCoercivity.inverseArray_mul w hx,action_one]

variable {μ : Measure Domain} (hμ : w.toWindow.targetMeasure≤μ)

def principalPull : Lp (Fiber rank) 2 μ→L[ℝ] Lp (Fiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.pullL w.toWindow (principalField w) (principalField_continuousOn w) hμ 2 (by norm_num)

def inverseMultiply : Lp (Fiber rank) 2 w.sourceMeasure→L[ℝ] Lp (Fiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w.toWindow (inverseField w) (inverseField_continuousOn w) 2

def inverseBound : ℝ := CompactChartOperator.bound w.toWindow (inverseField (rank := rank) w)

theorem inverseBound_nonneg : 0 ≤ inverseBound (rank := rank) w :=
  CompactChartOperator.bound_nonneg _ _

theorem inverseMultiply_principalPull (F : Lp (Fiber rank) 2 μ) :
    inverseMultiply w (principalPull w hμ F)=NonlinearChartRestriction.pullFrom w.toWindow hμ 2 (by norm_num) F := by
  apply Lp.ext
  filter_upwards [CompactChartOperator.multiply_ae w.toWindow (inverseField w) (inverseField_continuousOn w) 2
      (principalPull w hμ F),
    CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w) hμ 2 (by norm_num) F,
    NonlinearChartRestriction.pullFrom_ae w.toWindow hμ 2 (by norm_num) F,
    ae_restrict_mem w.open_patch.measurableSet] with x hi hp hr hx
  change inverseMultiply w (principalPull w hμ F) x=inverseField w x (principalPull w hμ F x) at hi
  change principalPull w hμ F x=principalField w x (F (NonlinearChartMeasure.point w.chart x)) at hp
  rw [hi,hp,hr]
  exact inverseField_principal w (w.toWindow.patch_source hx) _

def imagePush : Lp (Fiber rank) 2 w.sourceMeasure→L[ℝ] Lp (Fiber rank) 2 w.toWindow.targetMeasure :=
  (NonlinearChartLp.equivalence w.toWindow 2 (by norm_num)).symm.toContinuousLinearMap.comp (inverseMultiply w)

def imageBound : ℝ := NonlinearChartLp.pushBound w.toWindow 2*inverseBound (rank := rank) w

theorem imageBound_nonneg : 0 ≤ imageBound (rank := rank) w :=
  mul_nonneg ENNReal.toReal_nonneg (inverseBound_nonneg w)

theorem imagePush_principalPull (F : Lp (Fiber rank) 2 μ) :
    imagePush w (principalPull w hμ F)=NonlinearChartRestriction.restrictL hμ 2 F := by
  change NonlinearChartLp.push w.toWindow 2 (inverseMultiply w (principalPull w hμ F))=_
  rw [inverseMultiply_principalPull]
  change NonlinearChartLp.push w.toWindow 2
    (NonlinearChartLp.pull w.toWindow 2 (NonlinearChartRestriction.restrictL hμ 2 F))=_
  exact NonlinearChartLp.push_pull w.toWindow 2 _

theorem norm_imagePush_le (F : Lp (Fiber rank) 2 w.sourceMeasure) :
    ‖imagePush w F‖ ≤ imageBound (rank := rank) w*‖F‖ := by
  have hp := NonlinearChartLp.norm_push_le w.toWindow 2 (by norm_num) (inverseMultiply w F)
  have hi := CompactChartOperator.norm_multiplyL_le w.toWindow (inverseField w)
    (inverseField_continuousOn w) 2 F
  exact hp.trans ((mul_le_mul_of_nonneg_left hi ENNReal.toReal_nonneg).trans_eq (mul_assoc _ _ _).symm)

theorem norm_image_restriction_le (F : Lp (Fiber rank) 2 μ) :
    ‖NonlinearChartRestriction.restrictL hμ 2 F‖ ≤ imageBound (rank := rank) w*‖principalPull w hμ F‖ := by
  rw [←imagePush_principalPull w hμ F]
  exact norm_imagePush_le w _

end
end YangMillsUniqueness.Spatial.C2ThreeTensorImageInverse
