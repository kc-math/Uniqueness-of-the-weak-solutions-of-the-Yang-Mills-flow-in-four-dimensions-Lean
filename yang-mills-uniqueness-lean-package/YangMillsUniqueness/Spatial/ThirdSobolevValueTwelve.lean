import YangMillsUniqueness.Spatial.ThirdSobolevDrift

/-!
# The same W2,3 potential as a weak W1,12 pair

The proved ball Sobolev inequality gives a bounded linear L12 value map
on the actual W2,3 graph. Together with its constructed L12 gradient,
these are representatives of the same genuine distributional pair.
No bounded-potential or elliptic regularity statement is assumed here.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevValueTwelve
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev BallSpace (rank : ℕ) (c : Domain) (r : ℝ) :=
  ThirdSobolevGraph.Space (rank := rank) (ball c r)

def valueTwelve (z : BallSpace rank c r) : Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)) :=
  BallSubcriticalSobolevWeak.valueTwelve c hr (value (ball c r) z) (gradient (ball c r) z)
    (weak_gradient (ball c r) z)

theorem valueTwelve_ae (z : BallSpace rank c r) :
    valueTwelve c hr z =ᵐ[domainMeasure (ball c r)] value (ball c r) z :=
  BallSubcriticalSobolevWeak.valueTwelve_ae c hr _ _ _

theorem norm_valueTwelve_le (z : BallSpace rank c r) :
    ‖valueTwelve c hr z‖ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)*‖z‖ := by
  have hb := BallSubcriticalSobolevWeak.norm_valueTwelve_le c hr
    (value (ball c r) z) (gradient (ball c r) z) (weak_gradient (ball c r) z)
  calc
    _ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ)*
        (‖gradient (ball c r) z‖+(2/r)*‖value (ball c r) z‖) := hb
    _ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ)*(‖z‖+(2/r)*‖z‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_gradient_le _ z)
        (mul_le_mul_of_nonneg_left (norm_value_le _ z) (by positivity)))
        BallSubcriticalSobolev.smoothConstant.coe_nonneg
    _ = _ := by ring

def valueTwelveLinear : BallSpace rank c r →ₗ[ℝ]
    Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)) where
  toFun := valueTwelve c hr
  map_add' z w := by
    apply Lp.ext
    filter_upwards [valueTwelve_ae c hr (z+w), valueTwelve_ae c hr z, valueTwelve_ae c hr w,
      Lp.coeFn_add (value (ball c r) z) (value (ball c r) w),
      Lp.coeFn_add (valueTwelve c hr z) (valueTwelve c hr w)] with x hzw hz hw hq hv
    rw [map_add] at hzw
    change valueTwelve c hr (z+w) x = (valueTwelve c hr z+valueTwelve c hr w) x
    rw [hzw,hq,hv]
    change value (ball c r) z x+value (ball c r) w x = valueTwelve c hr z x+valueTwelve c hr w x
    rw [hz,hw]
  map_smul' s z := by
    apply Lp.ext
    filter_upwards [valueTwelve_ae c hr (s • z), valueTwelve_ae c hr z,
      Lp.coeFn_smul s (value (ball c r) z), Lp.coeFn_smul s (valueTwelve c hr z)] with x hsz hz hq hv
    rw [map_smul] at hsz
    change valueTwelve c hr (s • z) x = (s • valueTwelve c hr z) x
    rw [hsz,hq,hv]
    change s • value (ball c r) z x = s • valueTwelve c hr z x
    rw [hz]

def valueTwelveL : BallSpace rank c r →L[ℝ] Lp (MatrixFiber rank) 12 (domainMeasure (ball c r)) :=
  (valueTwelveLinear c hr).mkContinuous
    ((BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r)) (norm_valueTwelve_le c hr)

@[simp] theorem valueTwelveL_apply (z : BallSpace rank c r) :
    valueTwelveL c hr z = valueTwelve c hr z := rfl

theorem valueTwelveL_ae (z : BallSpace rank c r) :
    valueTwelveL c hr z =ᵐ[domainMeasure (ball c r)] value (ball c r) z := valueTwelve_ae c hr z

theorem norm_valueTwelveL_le :
    ‖valueTwelveL (rank := rank) c hr‖ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ)*(1+2/r) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_valueTwelve_le c hr)

/-- Both L12 classes are the same genuine value and spatial derivative. -/
theorem weak_gradient_twelve (z : BallSpace rank c r) :
    WeakGradient (ball c r) (valueTwelveL c hr z) (ThirdSobolevDrift.gradientTwelve c hr z) :=
  SmoothWeakGradient.weakGradient_congr (weak_gradient (ball c r) z)
    (valueTwelveL_ae c hr z).symm (ThirdSobolevDrift.gradientTwelve_ae c hr z).symm

end
end YangMillsUniqueness.Spatial.ThirdSobolevValueTwelve
