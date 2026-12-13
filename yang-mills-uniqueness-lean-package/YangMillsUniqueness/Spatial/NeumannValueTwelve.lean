import YangMillsUniqueness.Analysis.FiniteMeasureFourToThree
import YangMillsUniqueness.Spatial.BallNeumannCriticalGradient
import YangMillsUniqueness.Spatial.BallSubcriticalSobolevWeak

/-!
# An actual L12 value map for the constructed Neumann inverse

The proved H2 inverse has an actual L4 gradient. Its mean-zero value is
also L4. Faithful L4-to-L3 lowering gives a genuine weak W1,3 pair for
that same solution, so the proved weak Sobolev inequality constructs its
L12 value with a quantitative continuous-linear bound.

This is lower-order regularity for compatible L2 forcing. It does not
construct L3 Hessians or assert the missing W2,3 Neumann estimate.
-/

namespace YangMillsUniqueness.Spatial.NeumannValueTwelve
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed NeumannSmoothIdentification NeumannHessianOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

def volumeFactor (r : ℝ) : ℝ :=
  ‖Lp.const 12 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ)‖

theorem volumeFactor_nonneg (r : ℝ) : 0 ≤ volumeFactor r := norm_nonneg _

def valueFour (hr : 0 < r) : Forcing rank r →L[ℝ]
    Lp (MatrixFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) :=
  (WeakSobolevNeumann.valueL4L (ball (0 : Domain) r)
    (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr) (by positivity)).comp
      ((baseInverse hr).comp (compatibleForcing rank r).subtypeL)

theorem valueFour_ae (hr : 0 < r) (f : Forcing rank r) :
    valueFour hr f =ᵐ[domainMeasure (ball (0 : Domain) r)] baseValue hr f.val :=
  WeakSobolevNeumann.valueL4_ae (ball (0 : Domain) r)
    (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr) (baseInverse hr f.val)

theorem norm_valueFour_le (hr : 0 < r) (f : Forcing rank r) :
    ‖valueFour hr f‖ ≤ 136*r*(SmoothBallSobolev.smoothConstant : ℝ)*‖f‖ := by
  have hb := WeakSobolevNeumann.norm_valueL4_le (ball (0 : Domain) r)
    (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr) (baseInverse hr f.val)
  change ‖valueFour hr f‖ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖baseGradient hr f.val‖ at hb
  calc
    _ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖baseGradient hr f.val‖ := hb
    _ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*(8*r*‖f‖) :=
      mul_le_mul_of_nonneg_left (BallNeumannCriticalGradient.norm_baseGradient_le hr f) (by positivity)
    _ = _ := by ring

def valueThree (hr : 0 < r) : Forcing rank r →L[ℝ]
    Lp (MatrixFiber rank) 3 (domainMeasure (ball (0 : Domain) r)) :=
  (FiniteMeasureFourToThree.lower (domainMeasure (ball (0 : Domain) r))).comp (valueFour hr)

def gradientThree (hr : 0 < r) : Forcing rank r →L[ℝ]
    Lp (CoefficientFiber rank) 3 (domainMeasure (ball (0 : Domain) r)) :=
  (FiniteMeasureFourToThree.lower (domainMeasure (ball (0 : Domain) r))).comp
    (BallNeumannCriticalGradient.gradientFour hr)

theorem valueThree_ae (hr : 0 < r) (f : Forcing rank r) :
    valueThree hr f =ᵐ[domainMeasure (ball (0 : Domain) r)] baseValue hr f.val :=
  (FiniteMeasureFourToThree.lower_ae _ (valueFour hr f)).trans (valueFour_ae hr f)

theorem gradientThree_ae (hr : 0 < r) (f : Forcing rank r) :
    gradientThree hr f =ᵐ[domainMeasure (ball (0 : Domain) r)] baseGradient hr f.val :=
  (FiniteMeasureFourToThree.lower_ae _ (BallNeumannCriticalGradient.gradientFour hr f)).trans
    (BallNeumannCriticalGradient.gradientFour_ae hr f)

theorem weak_gradient_three (hr : 0 < r) (f : Forcing rank r) :
    WeakGradient (ball (0 : Domain) r) (valueThree hr f) (gradientThree hr f) := by
  have hw := ((mem_meanZeroGraph_iff (ball (0 : Domain) r)
    (baseInverse hr f.val).val).mp (baseInverse hr f.val).property).1
  exact SmoothWeakGradient.weakGradient_congr hw (valueThree_ae hr f).symm (gradientThree_ae hr f).symm

theorem norm_valueThree_le (hr : 0 < r) (f : Forcing rank r) :
    ‖valueThree hr f‖ ≤ volumeFactor r*(136*r*(SmoothBallSobolev.smoothConstant : ℝ)*‖f‖) :=
  (FiniteMeasureFourToThree.norm_lower_le _ (valueFour hr f)).trans
    (mul_le_mul_of_nonneg_left (norm_valueFour_le hr f) (volumeFactor_nonneg r))

theorem norm_gradientThree_le (hr : 0 < r) (f : Forcing rank r) :
    ‖gradientThree hr f‖ ≤ volumeFactor r*(68*(SmoothBallSobolev.smoothConstant : ℝ)*‖f‖) :=
  (FiniteMeasureFourToThree.norm_lower_le _ (BallNeumannCriticalGradient.gradientFour hr f)).trans
    (mul_le_mul_of_nonneg_left (BallNeumannCriticalGradient.norm_gradientFour_apply_le hr f)
      (volumeFactor_nonneg r))

def valueTwelve (hr : 0 < r) (f : Forcing rank r) :
    Lp (MatrixFiber rank) 12 (domainMeasure (ball (0 : Domain) r)) :=
  BallSubcriticalSobolevWeak.valueTwelve 0 hr (valueThree hr f) (gradientThree hr f) (weak_gradient_three hr f)

theorem valueTwelve_three_ae (hr : 0 < r) (f : Forcing rank r) :
    valueTwelve hr f =ᵐ[domainMeasure (ball (0 : Domain) r)] valueThree hr f :=
  BallSubcriticalSobolevWeak.valueTwelve_ae 0 hr _ _ _

theorem valueTwelve_ae (hr : 0 < r) (f : Forcing rank r) :
    valueTwelve hr f =ᵐ[domainMeasure (ball (0 : Domain) r)] baseValue hr f.val :=
  (valueTwelve_three_ae hr f).trans (valueThree_ae hr f)

def bound (r : ℝ) : ℝ := 340*(BallSubcriticalSobolev.smoothConstant : ℝ)*
  (SmoothBallSobolev.smoothConstant : ℝ)*volumeFactor r

theorem bound_nonneg (r : ℝ) : 0 ≤ bound r := by unfold bound volumeFactor; positivity

theorem norm_valueTwelve_le (hr : 0 < r) (f : Forcing rank r) :
    ‖valueTwelve hr f‖ ≤ bound r*‖f‖ := by
  have hb := BallSubcriticalSobolevWeak.norm_valueTwelve_le 0 hr
    (valueThree hr f) (gradientThree hr f) (weak_gradient_three hr f)
  calc
    _ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ)*
        (‖gradientThree hr f‖+(2/r)*‖valueThree hr f‖) := hb
    _ ≤ (BallSubcriticalSobolev.smoothConstant : ℝ)*
        (volumeFactor r*(68*(SmoothBallSobolev.smoothConstant : ℝ)*‖f‖)+
          (2/r)*(volumeFactor r*(136*r*(SmoothBallSobolev.smoothConstant : ℝ)*‖f‖))) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_gradientThree_le hr f)
        (mul_le_mul_of_nonneg_left (norm_valueThree_le hr f) (by positivity)))
        BallSubcriticalSobolev.smoothConstant.coe_nonneg
    _ = _ := by unfold bound; field_simp; ring

def valueTwelveLinear (hr : 0 < r) : Forcing rank r →ₗ[ℝ]
    Lp (MatrixFiber rank) 12 (domainMeasure (ball (0 : Domain) r)) where
  toFun := valueTwelve hr
  map_add' f g := by
    apply Lp.ext
    filter_upwards [valueTwelve_three_ae hr (f+g), valueTwelve_three_ae hr f, valueTwelve_three_ae hr g,
      Lp.coeFn_add (valueThree hr f) (valueThree hr g),
      Lp.coeFn_add (valueTwelve hr f) (valueTwelve hr g)] with x hfg hf hg hq hv
    rw [map_add] at hfg
    change valueTwelve hr (f+g) x = (valueTwelve hr f+valueTwelve hr g) x
    rw [hfg,hq,hv]
    change valueThree hr f x + valueThree hr g x = valueTwelve hr f x+valueTwelve hr g x
    rw [hf,hg]
  map_smul' s f := by
    apply Lp.ext
    filter_upwards [valueTwelve_three_ae hr (s • f), valueTwelve_three_ae hr f,
      Lp.coeFn_smul s (valueThree hr f), Lp.coeFn_smul s (valueTwelve hr f)] with x hsf hf hq hv
    rw [map_smul] at hsf
    change valueTwelve hr (s • f) x = (s • valueTwelve hr f) x
    rw [hsf,hq,hv]
    change s • valueThree hr f x = s • valueTwelve hr f x
    rw [hf]

def valueTwelveL (hr : 0 < r) : Forcing rank r →L[ℝ]
    Lp (MatrixFiber rank) 12 (domainMeasure (ball (0 : Domain) r)) :=
  (valueTwelveLinear hr).mkContinuous (bound r) (norm_valueTwelve_le hr)

@[simp] theorem valueTwelveL_apply (hr : 0 < r) (f : Forcing rank r) :
    valueTwelveL hr f = valueTwelve hr f := rfl

theorem norm_valueTwelveL_le (hr : 0 < r) : ‖valueTwelveL (rank := rank) hr‖ ≤ bound r :=
  ContinuousLinearMap.opNorm_le_bound _ (bound_nonneg r) (norm_valueTwelve_le hr)

end
end YangMillsUniqueness.Spatial.NeumannValueTwelve
