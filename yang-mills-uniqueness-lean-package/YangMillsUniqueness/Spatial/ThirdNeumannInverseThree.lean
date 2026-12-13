import YangMillsUniqueness.Spatial.ThirdNeumannApproximationCauchy

/-!
# The constructed actual W2,3 Neumann inverse

Compatible polynomial forcing has genuine smooth mean-zero, zero-normal
solutions. Their full W2,3 triples are Cauchy by the proved uniform matrix
Hessian estimate and the constructed lower-order maps. Completeness of
the actual Neumann domain produces a solution for every compatible L3
forcing. Continuity and injectivity identify its literal negative
Laplacian. The resulting actual operator is a continuous linear
equivalence, with a radius-independent Hessian bound.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannInverseThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannApproximation ThirdNeumannApproximationRange
open ThirdNeumannApproximationCauchy
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

def hessianOnDomain (hr : 0 < r) : ThirdNeumannOperator.Space rank hr →L[ℝ]
    ThirdSobolevGraph.Hessian (rank := rank) (ball (0 : Domain) r) :=
  (ThirdSobolevGraph.hessian (ball (0 : Domain) r)).comp (ThirdNeumannOperator.neumannDomain hr).subtypeL

/-- A genuine W2,3 solution exists for every actual compatible L3 forcing. -/
theorem exists_solution (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    ∃ z : ThirdNeumannOperator.Space rank hr, ThirdNeumannOperator.operator hr z = f ∧
      ‖hessianOnDomain hr z‖ ≤ MatrixNeumannHessianThree.constant rank*‖f‖ := by
  have hf : (∫ x, f.val x ∂domainMeasure (ball (0 : Domain) r)) = 0 :=
    (ThirdNeumannOperator.integralL_apply f.val).symm.trans f.property
  obtain ⟨A⟩ := nonempty_approximation hr f.val hf
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (domain_cauchy A hr hf)
  have hOp := ((ThirdNeumannOperator.operator hr).continuous.tendsto z).comp hz
  have hsrc : Tendsto (fun n => ThirdNeumannOperator.operator hr (domain A hr n)) atTop (𝓝 f) := by
    simp_rw [operator_domain_eq_source A hr]
    exact ThirdNeumannApproximationRange.sourceForcing_tendsto A f rfl
  have hH := ((hessianOnDomain (rank := rank) hr).continuous.tendsto z).comp hz
  have hb : ‖hessianOnDomain hr z‖ ≤ MatrixNeumannHessianThree.constant rank*‖f‖ :=
    le_of_tendsto_of_tendsto' hH.norm
      (A.source_tendsto.norm.const_mul (MatrixNeumannHessianThree.constant rank)) (hessian_bound A hr)
  exact ⟨z,tendsto_nhds_unique hOp hsrc,hb⟩

theorem operator_surjective (hr : 0 < r) : Function.Surjective (ThirdNeumannOperator.operator (rank := rank) hr) := by
  intro f
  obtain ⟨z,hz,_⟩ := exists_solution hr f
  exact ⟨z,hz⟩

theorem operator_bijective (hr : 0 < r) : Function.Bijective (ThirdNeumannOperator.operator (rank := rank) hr) :=
  ⟨ThirdNeumannIdentification.operator_injective hr,operator_surjective hr⟩

/-- The actual mean-zero zero-normal W2,3 Neumann operator is an equivalence. -/
def equivalence (hr : 0 < r) : ThirdNeumannOperator.Space rank hr ≃L[ℝ] ThirdNeumannOperator.Forcing rank r :=
  ContinuousLinearEquiv.ofBijective (ThirdNeumannOperator.operator hr)
    (by simpa only [LinearMap.ker_eq_bot,ContinuousLinearMap.coe_coe] using ThirdNeumannIdentification.operator_injective (rank := rank) hr)
    (by simpa only [LinearMap.range_eq_top,ContinuousLinearMap.coe_coe] using operator_surjective (rank := rank) hr)

def inverse (hr : 0 < r) : ThirdNeumannOperator.Forcing rank r →L[ℝ] ThirdNeumannOperator.Space rank hr :=
  (equivalence hr).symm.toContinuousLinearMap

theorem equivalence_toContinuousLinearMap (hr : 0 < r) :
    (equivalence (rank := rank) hr).toContinuousLinearMap = ThirdNeumannOperator.operator hr := rfl

theorem inverse_spec (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    ThirdNeumannOperator.operator hr (inverse hr f) = f := (equivalence hr).apply_symm_apply f

theorem inverse_operator (hr : 0 < r) (z : ThirdNeumannOperator.Space rank hr) :
    inverse hr (ThirdNeumannOperator.operator hr z) = z := (equivalence hr).symm_apply_apply z

theorem forward_inverse (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    ThirdNeumannOperator.operator hr (inverse hr f) = f := inverse_spec hr f

theorem inverse_forward (hr : 0 < r) (z : ThirdNeumannOperator.Space rank hr) :
    inverse hr (ThirdNeumannOperator.operator hr z) = z := inverse_operator hr z

theorem inverse_unique (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r)
    (z : ThirdNeumannOperator.Space rank hr) (hz : ThirdNeumannOperator.operator hr z = f) :
    z = inverse hr f :=
  ThirdNeumannIdentification.operator_injective hr (hz.trans (inverse_spec hr f).symm)

theorem negativeLaplacian_inverse (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    ThirdNeumannOperator.negativeLaplacian (inverse hr f).val = f.val := congrArg Subtype.val (inverse_spec hr f)

theorem value_mean_zero (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    (∫ x, ThirdSobolevGraph.value (ball (0 : Domain) r) (inverse hr f).val x
      ∂domainMeasure (ball (0 : Domain) r)) = 0 := ThirdNeumannOperator.mean_eq_zero hr (inverse hr f)

theorem normal_zero (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    ThirdNeumannOperator.normal hr (inverse hr f).val = 0 := ThirdNeumannOperator.normal_eq_zero hr (inverse hr f)

theorem energy_eq_baseInverse (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    ThirdNeumannIdentification.energy hr (inverse hr f) = NeumannSmoothIdentification.baseInverse hr
      (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) f.val) := by
  rw [ThirdNeumannIdentification.energy_eq_baseInverse,negativeLaplacian_inverse]

theorem norm_hessian_inverse_le (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    ‖hessianOnDomain hr (inverse hr f)‖ ≤ MatrixNeumannHessianThree.constant rank*‖f‖ := by
  obtain ⟨z,hz,hb⟩ := exists_solution hr f
  rw [← inverse_unique hr f z hz]
  exact hb

def hessian (hr : 0 < r) : ThirdNeumannOperator.Forcing rank r →L[ℝ]
    ThirdSobolevGraph.Hessian (rank := rank) (ball (0 : Domain) r) := (hessianOnDomain hr).comp (inverse hr)

/-- The actual inverse retains the uniform Hessian bound, for every radius. -/
theorem norm_hessian_le (hr : 0 < r) : ‖hessian (rank := rank) hr‖ ≤ MatrixNeumannHessianThree.constant rank :=
  ContinuousLinearMap.opNorm_le_bound _ (MatrixNeumannHessianThree.constant_nonneg rank) (norm_hessian_inverse_le hr)

theorem weak_gradient (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) :
    WeakGradient (ball (0 : Domain) r)
      (ThirdSobolevGraph.value (ball (0 : Domain) r) (inverse hr f).val)
      (ThirdSobolevGraph.gradient (ball (0 : Domain) r) (inverse hr f).val) :=
  ThirdSobolevGraph.weak_gradient _ (inverse hr f).val

theorem weak_hessian (hr : 0 < r) (f : ThirdNeumannOperator.Forcing rank r) (i : Fin 4) :
    WeakGradient (ball (0 : Domain) r)
      (fun x => ThirdSobolevGraph.gradient (ball (0 : Domain) r) (inverse hr f).val x i)
      (ThirdSobolevGraph.row (ball (0 : Domain) r) i (hessian hr f)) :=
  ThirdSobolevGraph.weak_hessian _ (inverse hr f).val i

end
end YangMillsUniqueness.Spatial.ThirdNeumannInverseThree
