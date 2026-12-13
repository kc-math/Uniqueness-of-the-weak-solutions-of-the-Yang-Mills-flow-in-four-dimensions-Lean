import YangMillsUniqueness.Spatial.NonlinearCoulombWeakConstraint
import YangMillsUniqueness.Spatial.ThirdSobolevNormalAlgebra

/-!
# The genuine analytic Coulomb map on the actual Neumann domain

Zero normal trace is retained by the same exponential, so the actual
gauge divergence has exactly zero integral. The map consequently takes
values in the complete compatible L3 forcing space. A bounded mean
projection supplies its analytic and strict differential structure; on
this domain the projection leaves every value unchanged.
-/

namespace YangMillsUniqueness.Spatial.NonlinearCoulombNeumann
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

private theorem mass_pos (hr : 0 < r) : 0 < (domainMeasure (ball (0 : Domain) r)).real univ := by
  rw [domainMeasure,measureReal_restrict_apply MeasurableSet.univ,univ_inter,measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0,mem_ball_self hr⟩).ne' measure_ball_lt_top.ne

private theorem integral_constant (v : MatrixFiber rank) :
    integralL (Lp.const 3 (domainMeasure (ball (0 : Domain) r)) v) =
      (domainMeasure (ball (0 : Domain) r)).real univ • v := by
  rw [integralL_apply,integral_congr_ae (Lp.coeFn_const _ _ _)]
  exact integral_const v

def center : ForcingValue rank r →L[ℝ] ForcingValue rank r :=
  ContinuousLinearMap.id ℝ _ -
    ((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ •
      (Lp.constL 3 (domainMeasure (ball (0 : Domain) r)) ℝ).comp integralL

theorem center_compatible (hr : 0 < r) (f : ForcingValue rank r) : integralL (center f) = 0 := by
  change integralL (f - ((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ •
    Lp.const 3 (domainMeasure (ball (0 : Domain) r)) (integralL f)) = 0
  rw [map_sub,map_smul,integral_constant,smul_smul,
    inv_mul_cancel₀ (mass_pos hr).ne',one_smul,sub_self]

theorem center_eq_self (f : ForcingValue rank r) (hf : integralL f = 0) : center f = f := by
  change f - ((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ •
    Lp.const 3 (domainMeasure (ball (0 : Domain) r)) (integralL f) = f
  rw [hf]
  simp only [map_zero,smul_zero,sub_zero]

def project (hr : 0 < r) : ForcingValue rank r →L[ℝ] Forcing rank r :=
  (center (rank := rank) (r := r)).codRestrict compatibleForcing (center_compatible hr)

theorem compatible (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (u : Space rank hr) :
    integralL (NonlinearCoulombMap.constraint 0 hr a u.val) = 0 := by
  rw [integralL_apply]
  exact NonlinearCoulombWeakConstraint.constraint_mean_of_normal hr a ha u.val
    (ThirdSobolevNormalAlgebra.normal_exponential_neumann hr u)

def constraint (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (u : Space rank hr) : Forcing rank r :=
  ⟨NonlinearCoulombMap.constraint 0 hr a u.val,compatible hr a ha u⟩

theorem constraint_eq_project (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (u : Space rank hr) :
    constraint hr a ha u = project hr (NonlinearCoulombMap.constraint 0 hr a u.val) := by
  apply Subtype.ext
  exact (center_eq_self _ (compatible hr a ha u)).symm

theorem analytic (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (u : Space rank hr) :
    AnalyticAt ℝ (constraint hr a ha) u := by
  have hc := (NonlinearCoulombMap.constraint_analytic 0 hr a u.val).comp
    ((neumannDomain (rank := rank) hr).subtypeL.analyticAt u)
  have hp := ((project (rank := rank) hr).analyticAt
    (NonlinearCoulombMap.constraint 0 hr a u.val)).comp
      (f := fun v : Space rank hr => NonlinearCoulombMap.constraint 0 hr a v.val) hc
  convert hp using 1
  funext v
  exact constraint_eq_project hr a ha v

def linearization (a : NonlinearCoulombData.Coefficient rank 0 r) :
    Space rank hr →L[ℝ] Forcing rank r :=
  (project hr).comp ((NonlinearCoulombDerivative.linearization 0 hr a).comp
    (neumannDomain (rank := rank) hr).subtypeL)

theorem strict_derivative_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    HasStrictFDerivAt (constraint hr a ha) (linearization hr a) 0 := by
  have hc := (NonlinearCoulombDerivative.strict_derivative_zero 0 hr a).comp
    (0 : Space rank hr) ((neumannDomain (rank := rank) hr).subtypeL.hasStrictFDerivAt)
  have hp := ((project (rank := rank) hr).hasStrictFDerivAt).comp
    (0 : Space rank hr) hc
  convert hp using 1
  · funext u
    exact constraint_eq_project hr a ha u
  · rfl

theorem linearization_value (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    (compatibleForcing (rank := rank) (r := r)).subtypeL.comp (linearization hr a) =
      (NonlinearCoulombDerivative.linearization 0 hr a).comp (neumannDomain (rank := rank) hr).subtypeL := by
  have h := (compatibleForcing (rank := rank) (r := r)).subtypeL.hasFDerivAt.comp (0 : Space rank hr)
    (strict_derivative_zero hr a ha).hasFDerivAt
  have hc := (NonlinearCoulombDerivative.strict_derivative_zero 0 hr a).hasFDerivAt.comp
    (0 : Space rank hr) ((neumannDomain (rank := rank) hr).subtypeL.hasFDerivAt)
  exact h.unique hc

theorem linearization_ae (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (u : Space rank hr) :
    (linearization hr a u).val =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => ∑ i : Fin 4,
      (ThirdSobolevGraph.hessian (ball (0 : Domain) r) u.val x i i +
        ⁅a x i,ThirdSobolevGraph.gradient (ball (0 : Domain) r) u.val x i⁆) := by
  have hv := congrArg (fun L : Space rank hr →L[ℝ] ForcingValue rank r => L u)
    (linearization_value hr a ha)
  change (linearization hr a u).val = NonlinearCoulombDerivative.linearization 0 hr a u.val at hv
  rw [hv]
  exact NonlinearCoulombDerivative.linearization_ae 0 hr a u.val

@[simp] theorem constraint_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) : constraint hr a ha 0 = 0 := by
  apply Subtype.ext
  exact NonlinearCoulombMap.constraint_zero 0 hr a

theorem full_weak (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (u : Space rank hr)
    (w : NonlinearCoulombGeometric.Test rank r) :
    inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val) (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (constraint hr a ha u).val)
        (SobolevTraceLinear.graphValue w) :=
  NonlinearCoulombWeakConstraint.full_weak_of_normal hr a ha u.val
    (ThirdSobolevNormalAlgebra.normal_exponential_neumann hr u) w

theorem hasDivergence (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (u : Space rank hr) :
    WeakDivergence.HasDivergence (ball (0 : Domain) r)
      (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val) (constraint hr a ha u).val :=
  NonlinearCoulombWeakConstraint.hasDivergence_of_normal hr a ha u.val
    (ThirdSobolevNormalAlgebra.normal_exponential_neumann hr u)

end
end YangMillsUniqueness.Spatial.NonlinearCoulombNeumann
