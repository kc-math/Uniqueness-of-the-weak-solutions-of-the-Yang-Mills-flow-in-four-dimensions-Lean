import YangMillsUniqueness.Spatial.NeumannHessianOperator
import YangMillsUniqueness.Spatial.WeakBallCritical

/-!
# The actual critical gradient map of the full-ball Neumann inverse

The variational energy identity and the proved mean-zero Poincare bound
control the L2 gradient by 8r times the forcing. Each retained derivative
and its constructed Hessian row form a genuine H1 pair. The actual ball
Sobolev inequality then constructs an L4 representative of that same
derivative. Finite Euclidean assembly gives a bounded L4 gradient map,
with constant 68 C0 independent of the radius and matrix rank.
-/

namespace YangMillsUniqueness.Spatial.BallNeumannCriticalGradient
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed NeumannSmoothIdentification NeumannHessianOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

theorem norm_baseGradient_le (hr : 0 < r) (f : Forcing rank r) : ‖baseGradient hr f.val‖ ≤ 8*r*‖f‖ := by
  let z := baseInverse (rank := rank) (c := (0 : Domain)) hr f.val
  have hw := (mem_meanZeroGraph_iff (ball (0 : Domain) r) z.val).mp z.property
  have hp : ‖baseValue hr f.val‖ ≤ 8*r*‖baseGradient hr f.val‖ :=
    WeakBallPoincare.meanZeroPoincare_ball 0 hr _ _ hw.1 hw.2
  have he := baseInverse_full_spec hr f.val (forcing_mean f) (SobolevTraceLinear.meanInclusion z)
  change inner ℝ (baseGradient hr f.val) (baseGradient hr f.val) =
    inner ℝ f.val (baseValue hr f.val) at he
  rw [real_inner_self_eq_norm_sq] at he
  have hb := (le_abs_self (inner ℝ f.val (baseValue hr f.val))).trans
    (abs_real_inner_le_norm f.val (baseValue hr f.val))
  have hm := mul_le_mul_of_nonneg_left hp (norm_nonneg f.val)
  by_cases hz : ‖baseGradient hr f.val‖ = 0
  · rw [hz]
    positivity
  · have hd : 0 < ‖baseGradient hr f.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    change ‖baseGradient hr f.val‖ ≤ 8*r*‖f.val‖
    nlinarith

theorem norm_derivativeValue_le (hr : 0 < r) (f : Forcing rank r) (j : Fin 4) :
    ‖derivativeValue hr j f‖ ≤ 8*r*‖f‖ := by
  have hp : ‖PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => by simpa only [one_mul, PiLp.proj_apply] using PiLp.norm_apply_le v j)
  have hb := ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).norm_compLp_le (baseGradient hr f.val)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg (baseGradient hr f.val)))
  exact hb.trans (norm_baseGradient_le hr f)

def componentFour (hr : 0 < r) (j : Fin 4) (f : Forcing rank r) :
    Lp (MatrixFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) :=
  WeakBallCritical.valueFour 0 hr (derivativeValue hr j f) (rowL hr j f)
    (selectedRows_weak_projection hr f j)

theorem componentFour_ae (hr : 0 < r) (j : Fin 4) (f : Forcing rank r) :
    componentFour hr j f =ᵐ[domainMeasure (ball (0 : Domain) r)] derivativeValue hr j f :=
  WeakBallCritical.valueFour_ae 0 hr _ _ _

theorem componentFour_gradient_ae (hr : 0 < r) (j : Fin 4) (f : Forcing rank r) :
    componentFour hr j f =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => baseGradient hr f.val x j :=
  (componentFour_ae hr j f).trans (coefficientProjection_ae (ball (0 : Domain) r) j (baseGradient hr f.val))

theorem norm_componentFour_le (hr : 0 < r) (j : Fin 4) (f : Forcing rank r) :
    ‖componentFour hr j f‖ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖f‖ := by
  have hb := WeakBallCritical.norm_valueFour_le 0 hr (derivativeValue hr j f) (rowL hr j f)
    (selectedRows_weak_projection hr f j)
  calc
    _ ≤ (SmoothBallSobolev.smoothConstant : ℝ)*(‖rowL hr j f‖+(2/r)*‖derivativeValue hr j f‖) := hb
    _ ≤ (SmoothBallSobolev.smoothConstant : ℝ)*(‖f‖+(2/r)*(8*r*‖f‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_selectedRows_le hr f j)
        (mul_le_mul_of_nonneg_left (norm_derivativeValue_le hr f j) (by positivity)))
        SmoothBallSobolev.smoothConstant.coe_nonneg
    _ = _ := by field_simp; ring

def componentFourLinear (hr : 0 < r) (j : Fin 4) : Forcing rank r →ₗ[ℝ]
    Lp (MatrixFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) where
  toFun := componentFour hr j
  map_add' f g := by
    apply Lp.ext
    filter_upwards [componentFour_ae hr j (f+g), componentFour_ae hr j f, componentFour_ae hr j g,
      Lp.coeFn_add (componentFour hr j f) (componentFour hr j g),
      Lp.coeFn_add (derivativeValue hr j f) (derivativeValue hr j g)] with x hfg hf hg hx hy
    change componentFour hr j (f+g) x = (componentFour hr j f+componentFour hr j g) x
    rw [map_add] at hfg
    rw [hfg,hx]
    rw [hy]
    change _ = componentFour hr j f x+componentFour hr j g x
    rw [hf,hg]
    rfl
  map_smul' s f := by
    apply Lp.ext
    filter_upwards [componentFour_ae hr j (s • f), componentFour_ae hr j f,
      Lp.coeFn_smul s (componentFour hr j f), Lp.coeFn_smul s (derivativeValue hr j f)] with x hs hf hx hy
    change componentFour hr j (s • f) x = (s • componentFour hr j f) x
    rw [map_smul] at hs
    rw [hs,hx]
    rw [hy]
    change s • derivativeValue hr j f x = s • componentFour hr j f x
    rw [hf]

def componentFourL (hr : 0 < r) (j : Fin 4) : Forcing rank r →L[ℝ]
    Lp (MatrixFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) :=
  (componentFourLinear hr j).mkContinuous (17*(SmoothBallSobolev.smoothConstant : ℝ)) (norm_componentFour_le hr j)

def gradientFour (hr : 0 < r) : Forcing rank r →L[ℝ]
    Lp (CoefficientFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) :=
  ∑ j : Fin 4, ((HilbertArrayLp.single (V := MatrixFiber rank) j).compLpL 4
    (domainMeasure (ball (0 : Domain) r))).comp (componentFourL hr j)

theorem gradientFour_assemble (hr : 0 < r) (f : Forcing rank r) :
    gradientFour hr f = HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 4 (fun j => componentFour hr j f) := by
  rw [HilbertArrayLp.assemble_eq_sum]
  simp only [gradientFour, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

theorem gradientFour_ae (hr : 0 < r) (f : Forcing rank r) :
    gradientFour hr f =ᵐ[domainMeasure (ball (0 : Domain) r)] baseGradient hr f.val := by
  rw [gradientFour_assemble]
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball (0 : Domain) r)) 4
    (fun j => componentFour hr j f), ae_all_iff.mpr (fun j => componentFour_gradient_ae hr j f)] with x hx hi
  exact hx.trans (PiLp.ext fun j => hi j)

theorem norm_gradientFour_apply_le (hr : 0 < r) (f : Forcing rank r) :
    ‖gradientFour hr f‖ ≤ (68*(SmoothBallSobolev.smoothConstant : ℝ))*‖f‖ := by
  rw [gradientFour_assemble]
  calc
    _ ≤ ∑ j : Fin 4, ‖componentFour hr j f‖ := HilbertArrayLp.norm_assemble_le_sum _ _ _
    _ ≤ ∑ _j : Fin 4, (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖f‖ :=
      Finset.sum_le_sum fun j _ => norm_componentFour_le hr j f
    _ = _ := by simp; ring

theorem norm_gradientFour_le (hr : 0 < r) :
    ‖gradientFour (rank := rank) hr‖ ≤ 68*(SmoothBallSobolev.smoothConstant : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_gradientFour_apply_le hr)

end
end YangMillsUniqueness.Spatial.BallNeumannCriticalGradient
