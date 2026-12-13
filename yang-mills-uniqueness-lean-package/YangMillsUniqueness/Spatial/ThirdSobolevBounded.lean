import YangMillsUniqueness.Spatial.BallBoundedPotentialWeak
import YangMillsUniqueness.Spatial.ThirdSobolevValueTwelve

/-!
# The same W2,3 potential has a bounded linear Linfinity realization

Actual W2,3 values and gradients first form the proved weak W1,12 pair.
The full-ball weak bounded-potential estimate constructs its Linfinity
class. Almost-everywhere identification proves linearity and retains the
same genuine potential. This embedding does not construct a W2,3 Neumann
solution or prove nonlinear smoothness of the gauge map.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevBounded
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev BallSpace (rank : ℕ) (c : Domain) (r : ℝ) :=
  ThirdSobolevGraph.Space (rank := rank) (ball c r)

def bound (c : Domain) (r : ℝ) : ℝ :=
  BallBoundedPotentialSmooth.factor c (r/2) *
    ((BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r) +
      (2048/3 : ℝ)*r*(4*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)))

theorem bound_nonneg (hr : 0 < r) : 0 ≤ bound c r := by
  unfold bound
  exact mul_nonneg (BallBoundedPotentialSmooth.factor_nonneg _ _)
    (add_nonneg (mul_nonneg BallSubcriticalSobolev.smoothConstant.coe_nonneg (by positivity))
      (by positivity))

def valueInfinity (z : BallSpace rank c r) : Lp (MatrixFiber rank) ∞ (domainMeasure (ball c r)) :=
  BallBoundedPotentialWeak.valueInfinity c hr
    (ThirdSobolevValueTwelve.valueTwelveL c hr z) (ThirdSobolevDrift.gradientTwelve c hr z)
    (ThirdSobolevValueTwelve.weak_gradient_twelve c hr z)

theorem valueInfinity_ae (z : BallSpace rank c r) :
    valueInfinity c hr z =ᵐ[domainMeasure (ball c r)] value (ball c r) z :=
  (BallBoundedPotentialWeak.valueInfinity_ae c hr _ _ _).trans
    (ThirdSobolevValueTwelve.valueTwelveL_ae c hr z)

theorem norm_valueInfinity_le (z : BallSpace rank c r) : ‖valueInfinity c hr z‖ ≤ bound c r*‖z‖ := by
  have hb := BallBoundedPotentialWeak.norm_valueInfinity_le c hr
    (ThirdSobolevValueTwelve.valueTwelveL c hr z) (ThirdSobolevDrift.gradientTwelve c hr z)
    (ThirdSobolevValueTwelve.weak_gradient_twelve c hr z)
  calc
    _ ≤ BallBoundedPotentialSmooth.factor c (r/2)*
        (‖ThirdSobolevValueTwelve.valueTwelveL c hr z‖+
          (2048/3 : ℝ)*r*‖ThirdSobolevDrift.gradientTwelve c hr z‖) := hb
    _ ≤ BallBoundedPotentialSmooth.factor c (r/2)*
        ((BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖z‖+
          (2048/3 : ℝ)*r*(4*(BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖z‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (ThirdSobolevValueTwelve.norm_valueTwelve_le c hr z)
        (mul_le_mul_of_nonneg_left (ThirdSobolevDrift.norm_gradientTwelve_apply_le c hr z)
          (by positivity))) (BallBoundedPotentialSmooth.factor_nonneg _ _)
    _ = _ := by unfold bound; ring

def valueInfinityLinear : BallSpace rank c r →ₗ[ℝ]
    Lp (MatrixFiber rank) ∞ (domainMeasure (ball c r)) where
  toFun := valueInfinity c hr
  map_add' z w := by
    apply Lp.ext
    filter_upwards [valueInfinity_ae c hr (z+w), valueInfinity_ae c hr z, valueInfinity_ae c hr w,
      Lp.coeFn_add (value (ball c r) z) (value (ball c r) w),
      Lp.coeFn_add (valueInfinity c hr z) (valueInfinity c hr w)] with x hzw hz hw hq hv
    rw [map_add] at hzw
    change valueInfinity c hr (z+w) x = (valueInfinity c hr z+valueInfinity c hr w) x
    rw [hzw,hq,hv]
    change value (ball c r) z x+value (ball c r) w x = valueInfinity c hr z x+valueInfinity c hr w x
    rw [hz,hw]
  map_smul' s z := by
    apply Lp.ext
    filter_upwards [valueInfinity_ae c hr (s • z), valueInfinity_ae c hr z,
      Lp.coeFn_smul s (value (ball c r) z), Lp.coeFn_smul s (valueInfinity c hr z)] with x hsz hz hq hv
    rw [map_smul] at hsz
    change valueInfinity c hr (s • z) x = (s • valueInfinity c hr z) x
    rw [hsz,hq,hv]
    change s • value (ball c r) z x = s • valueInfinity c hr z x
    rw [hz]

def valueInfinityL : BallSpace rank c r →L[ℝ] Lp (MatrixFiber rank) ∞ (domainMeasure (ball c r)) :=
  (valueInfinityLinear c hr).mkContinuous (bound c r) (norm_valueInfinity_le c hr)

@[simp] theorem valueInfinityL_apply (z : BallSpace rank c r) :
    valueInfinityL c hr z = valueInfinity c hr z := rfl

theorem valueInfinityL_ae (z : BallSpace rank c r) :
    valueInfinityL c hr z =ᵐ[domainMeasure (ball c r)] value (ball c r) z := valueInfinity_ae c hr z

theorem norm_valueInfinityL_le : ‖valueInfinityL (rank := rank) c hr‖ ≤ bound c r :=
  ContinuousLinearMap.opNorm_le_bound _ (bound_nonneg c hr) (norm_valueInfinity_le c hr)

end
end YangMillsUniqueness.Spatial.ThirdSobolevBounded
