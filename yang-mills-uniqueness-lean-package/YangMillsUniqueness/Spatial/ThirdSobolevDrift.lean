import YangMillsUniqueness.Spatial.ThirdSobolevGraph
import YangMillsUniqueness.Spatial.BallSubcriticalSobolevWeak
import YangMillsUniqueness.Spatial.CoulombDriftThree

/-!
# The actual L12 gradient and L3 Coulomb drift on W2,3

Every genuine W2,3 tuple on a four-ball has its same weak gradient in
L12. This assignment is a bounded linear map, obtained componentwise
from the proved weak Sobolev estimate. Its commutator with an actual L4
coefficient is genuine L3 forcing; full normal Coulomb testing makes the
forcing exactly mean zero. No Neumann regularity or inverse is asserted.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevDrift
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev BallSpace (rank : ℕ) (c : Domain) (r : ℝ) := Space (rank := rank) (ball c r)

def componentTwelve (i : Fin 4) (z : BallSpace rank c r) :
    Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)) :=
  BallSubcriticalSobolevWeak.valueTwelve c hr
    (component (ball c r) i (gradient (ball c r) z))
    (row (ball c r) i (hessian (ball c r) z))
    (weak_hessian_component (ball c r) z i)

theorem componentTwelve_ae (i : Fin 4) (z : BallSpace rank c r) :
    componentTwelve c hr i z =ᵐ[domainMeasure (ball c r)] component (ball c r) i (gradient (ball c r) z) :=
  BallSubcriticalSobolevWeak.valueTwelve_ae c hr _ _ _

theorem componentTwelve_gradient_ae (i : Fin 4) (z : BallSpace rank c r) :
    componentTwelve c hr i z =ᵐ[domainMeasure (ball c r)] fun x => gradient (ball c r) z x i :=
  (componentTwelve_ae c hr i z).trans (component_ae (ball c r) i (gradient (ball c r) z))

theorem norm_componentTwelve_le (i : Fin 4) (z : BallSpace rank c r) :
    ‖componentTwelve c hr i z‖ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ) * (1+2/r)*‖z‖ := by
  have hb := BallSubcriticalSobolevWeak.norm_valueTwelve_le c hr
    (component (ball c r) i (gradient (ball c r) z))
    (row (ball c r) i (hessian (ball c r) z)) (weak_hessian_component (ball c r) z i)
  calc
    _ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ) *
        (‖row (ball c r) i (hessian (ball c r) z)‖ +
          (2/r)*‖component (ball c r) i (gradient (ball c r) z)‖) := hb
    _ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ) * (‖z‖+(2/r)*‖z‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        ((norm_row_le (ball c r) i _).trans (norm_hessian_le (ball c r) z))
        (mul_le_mul_of_nonneg_left
          ((norm_component_le (ball c r) i _).trans (norm_gradient_le (ball c r) z)) (by positivity)))
        BallSubcriticalSobolev.smoothConstant.coe_nonneg
    _ = _ := by ring

def componentLinear (i : Fin 4) : BallSpace rank c r →ₗ[ℝ]
    Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)) where
  toFun := componentTwelve c hr i
  map_add' z w := by
    apply Lp.ext
    filter_upwards [componentTwelve_ae c hr i (z+w), componentTwelve_ae c hr i z,
      componentTwelve_ae c hr i w, Lp.coeFn_add (componentTwelve c hr i z) (componentTwelve c hr i w),
      Lp.coeFn_add (component (ball c r) i (gradient (ball c r) z))
        (component (ball c r) i (gradient (ball c r) w))] with x hzw hz hw hx hy
    change componentTwelve c hr i (z+w) x = (componentTwelve c hr i z+componentTwelve c hr i w) x
    simp only [map_add] at hzw
    rw [hzw,hx,hy]
    change _ = componentTwelve c hr i z x + componentTwelve c hr i w x
    rw [hz,hw]
    rfl
  map_smul' s z := by
    apply Lp.ext
    filter_upwards [componentTwelve_ae c hr i (s • z), componentTwelve_ae c hr i z,
      Lp.coeFn_smul s (componentTwelve c hr i z),
      Lp.coeFn_smul s (component (ball c r) i (gradient (ball c r) z))] with x hs hz hx hy
    change componentTwelve c hr i (s • z) x = (s • componentTwelve c hr i z) x
    simp only [map_smul] at hs
    rw [hs,hx,hy]
    change s • component (ball c r) i (gradient (ball c r) z) x = s • componentTwelve c hr i z x
    rw [hz]

def componentL (i : Fin 4) : BallSpace rank c r →L[ℝ]
    Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)) :=
  (componentLinear c hr i).mkContinuous
    ((BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)) (norm_componentTwelve_le c hr i)

def gradientTwelve : BallSpace rank c r →L[ℝ]
    Lp (CoefficientFiber rank) 12 (domainMeasure (ball c r)) :=
  ∑ i : Fin 4, ((HilbertArrayLp.single (V := MatrixFiber rank) i).compLpL 12
    (domainMeasure (ball c r))).comp (componentL c hr i)

theorem gradientTwelve_assemble (z : BallSpace rank c r) :
    gradientTwelve c hr z = HilbertArrayLp.assemble (domainMeasure (ball c r)) 12
      (fun i => componentTwelve c hr i z) := by
  rw [HilbertArrayLp.assemble_eq_sum]
  simp only [gradientTwelve, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

theorem gradientTwelve_ae (z : BallSpace rank c r) :
    gradientTwelve c hr z =ᵐ[domainMeasure (ball c r)] gradient (ball c r) z := by
  rw [gradientTwelve_assemble]
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 12
    (fun i => componentTwelve c hr i z),
    ae_all_iff.mpr (fun i => componentTwelve_gradient_ae c hr i z)] with x hx hi
  exact hx.trans (PiLp.ext fun i => hi i)

theorem norm_gradientTwelve_apply_le (z : BallSpace rank c r) :
    ‖gradientTwelve c hr z‖ ≤ 4*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖z‖ := by
  rw [gradientTwelve_assemble]
  calc
    _ ≤ ∑ i : Fin 4, ‖componentTwelve c hr i z‖ := HilbertArrayLp.norm_assemble_le_sum _ _ _
    _ ≤ ∑ _i : Fin 4, (BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖z‖ :=
      Finset.sum_le_sum fun i _ => norm_componentTwelve_le c hr i z
    _ = _ := by simp; ring

theorem norm_gradientTwelve_le :
    ‖gradientTwelve (rank := rank) c hr‖ ≤ 4*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_gradientTwelve_apply_le c hr)

/-- Actual commutator forcing; the coefficient need only be L4. -/
def drift (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) :
    BallSpace rank c r →L[ℝ] Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)) :=
  (CoulombDriftThree.contraction (domainMeasure (ball c r)) a).comp (gradientTwelve c hr)

/-- The L4 coefficient-to-drift assignment is itself continuous linear. -/
def driftL : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) →L[ℝ]
    BallSpace rank c r →L[ℝ] Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)) :=
  ((ContinuousLinearMap.compL ℝ (BallSpace rank c r)
    (Lp (CoefficientFiber rank) 12 (domainMeasure (ball c r)))
    (Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)))).flip (gradientTwelve c hr)).comp
      (CoulombDriftThree.contraction (domainMeasure (ball c r)))

@[simp] theorem driftL_apply (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) :
    driftL (rank := rank) c hr a = drift (rank := rank) c hr a := rfl

theorem drift_ae (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (z : BallSpace rank c r) :
    drift c hr a z =ᵐ[domainMeasure (ball c r)] fun x =>
      CoulombDriftCompatibility.pointwise (a x) (gradient (ball c r) z x) := by
  filter_upwards [CoulombDriftThree.contraction_ae (domainMeasure (ball c r)) a (gradientTwelve c hr z),
    gradientTwelve_ae c hr z] with x hx hy
  exact hx.trans (congrArg (CoulombDriftCompatibility.pointwise (a x)) hy)

theorem norm_drift_apply_le (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (z : BallSpace rank c r) :
    ‖drift c hr a z‖ ≤ 8*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖a‖*‖z‖ := by
  apply (CoulombDriftThree.norm_contraction_le (domainMeasure (ball c r)) a (gradientTwelve c hr z)).trans
  calc
    _ ≤ 2*‖a‖*(4*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖z‖) :=
      mul_le_mul_of_nonneg_left (norm_gradientTwelve_apply_le c hr z) (by positivity)
    _ = _ := by ring

theorem norm_drift_le (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) :
    ‖drift c hr a‖ ≤ 8*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_drift_apply_le c hr a)

theorem norm_driftL_le :
    ‖driftL (rank := rank) c hr‖ ≤ 8*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_drift_le c hr)

theorem integral_drift_eq_zero (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : WeakNormalCoulomb (ball c r) a) (z : BallSpace rank c r) :
    (∫ x, drift c hr a z x ∂domainMeasure (ball c r)) = 0 := by
  have hw : WeakGradient (ball c r)
      (FiniteMeasureThree.lower (domainMeasure (ball c r)) (value (ball c r) z))
      (FiniteMeasureThree.lower (domainMeasure (ball c r)) (gradient (ball c r) z)) :=
    SmoothWeakGradient.weakGradient_congr (weak_gradient (ball c r) z)
      (FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (value (ball c r) z)).symm
      (FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (gradient (ball c r) z)).symm
  exact CoulombDriftThree.integral_contraction_eq_zero (ball c r) a (gradientTwelve c hr z)
    (FiniteMeasureThree.lower (domainMeasure (ball c r)) (value (ball c r) z))
    (FiniteMeasureThree.lower (domainMeasure (ball c r)) (gradient (ball c r) z)) hw
    ((gradientTwelve_ae c hr z).trans
      (FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (gradient (ball c r) z)).symm) ha

end
end YangMillsUniqueness.Spatial.ThirdSobolevDrift
