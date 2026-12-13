import YangMillsUniqueness.Spatial.ParametricCoulombNeumann
import YangMillsUniqueness.Spatial.ThirdSobolevExt

/-!
# The genuine transformed coefficient is continuous in L4

The actual W2,3 exponential, its bounded value and its genuine L4 weak
gradient construct the literal transformed coefficient in L4. Its
faithful L2 inclusion is the same flux used by the proved nonlinear
weak divergence identity. Joint continuity supplies strict norm margins
at an actual base coefficient, without constructing or assuming a node.
-/

namespace YangMillsUniqueness.Spatial.CoulombFluxFour
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (6 : ℝ≥0∞) 12 4 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)
local notation "μₓ" => domainMeasure (ball (0 : Domain) r)
abbrev Strong (rank : ℕ) (r : ℝ) := ThirdSobolevGraph.Space (rank := rank) (ball (0 : Domain) r)
abbrev Coefficient (rank : ℕ) (r : ℝ) := NonlinearCoulombData.Coefficient rank 0 r

def lowerFour (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Lp V 12 μₓ →L[ℝ] Lp V 4 μₓ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μₓ 6 12 4 (Lp.const 6 μₓ (1 : ℝ))

theorem lowerFour_ae (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (z : Lp V 12 μₓ) :
    lowerFour (r := r) V z =ᵐ[μₓ] z := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder (r := 4)
    (Lp.const 6 μₓ (1 : ℝ)) z
  filter_upwards [h,Lp.coeFn_const 6 μₓ (1 : ℝ)] with x hx hc
  simpa only [lowerFour,ContinuousLinearMap.holderL_apply_apply,ContinuousLinearMap.lsmul_apply,
    hc,Function.const_apply,one_smul] using hx

def gradientFourL : Strong rank r →L[ℝ] Coefficient rank r :=
  (lowerFour (r := r) (CoefficientFiber rank)).comp (ThirdSobolevDrift.gradientTwelve 0 hr)

theorem gradientFourL_ae (u : Strong rank r) :
    gradientFourL hr u =ᵐ[μₓ] gradient (ball (0 : Domain) r) u :=
  (lowerFour_ae (r := r) (CoefficientFiber rank) (ThirdSobolevDrift.gradientTwelve 0 hr u)).trans
    (ThirdSobolevDrift.gradientTwelve_ae 0 hr u)

def leftL : Strong rank r →L[ℝ] Coefficient rank r →L[ℝ] Coefficient rank r :=
  (WeakMatrixProduct.leftCoefficients.holderL μₓ ∞ 4 4).comp
    (ThirdSobolevBounded.valueInfinityL 0 hr)

def rightL : Strong rank r →L[ℝ] Coefficient rank r →L[ℝ] Coefficient rank r :=
  (SmoothMatrixMultiplier.rightCoefficients.holderL μₓ ∞ 4 4).comp
    (ThirdSobolevBounded.valueInfinityL 0 hr)

theorem leftL_ae (T : Strong rank r) (a : Coefficient rank r) :
    ∀ᵐ x ∂μₓ, ∀ i, leftL hr T a x i = value (ball (0 : Domain) r) T x * a x i := by
  filter_upwards [(WeakMatrixProduct.leftCoefficients (rank := rank)).coeFn_holder (r := 4)
    (ThirdSobolevBounded.valueInfinityL 0 hr T) a,ThirdSobolevBounded.valueInfinityL_ae 0 hr T]
    with x hp hT
  intro i
  exact congrArg (fun D : CoefficientFiber rank => D i) hp |>.trans
    (by simp only [WeakMatrixProduct.leftCoefficients_apply,hT])

theorem rightL_ae (S : Strong rank r) (a : Coefficient rank r) :
    ∀ᵐ x ∂μₓ, ∀ i, rightL hr S a x i = a x i * value (ball (0 : Domain) r) S x := by
  filter_upwards [(SmoothMatrixMultiplier.rightCoefficients (rank := rank)).coeFn_holder (r := 4)
    (ThirdSobolevBounded.valueInfinityL 0 hr S) a,ThirdSobolevBounded.valueInfinityL_ae 0 hr S]
    with x hp hS
  intro i
  exact congrArg (fun D : CoefficientFiber rank => D i) hp |>.trans
    (by simp only [SmoothMatrixMultiplier.rightCoefficients_apply,hS])

def gaugeFlux (a : Coefficient rank r) (u : Strong rank r) : Coefficient rank r :=
  rightL hr (ThirdSobolevAlgebra.exponential 0 hr u)
      (leftL hr (ThirdSobolevAlgebra.exponential 0 hr (-u)) a) +
    leftL hr (ThirdSobolevAlgebra.exponential 0 hr (-u))
      (gradientFourL hr (ThirdSobolevAlgebra.exponential 0 hr u))

theorem gaugeFlux_ae (a : Coefficient rank r) (u : Strong rank r) :
    ∀ᵐ x ∂μₓ, ∀ i,
      gaugeFlux hr a u x i =
        value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u)) x * a x i *
          value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr u) x +
        value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u)) x *
          gradient (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr u) x i := by
  filter_upwards [Lp.coeFn_add
      (rightL hr (ThirdSobolevAlgebra.exponential 0 hr u)
        (leftL hr (ThirdSobolevAlgebra.exponential 0 hr (-u)) a))
      (leftL hr (ThirdSobolevAlgebra.exponential 0 hr (-u))
        (gradientFourL hr (ThirdSobolevAlgebra.exponential 0 hr u))),
    rightL_ae hr (ThirdSobolevAlgebra.exponential 0 hr u)
      (leftL hr (ThirdSobolevAlgebra.exponential 0 hr (-u)) a),
    leftL_ae hr (ThirdSobolevAlgebra.exponential 0 hr (-u)) a,
    leftL_ae hr (ThirdSobolevAlgebra.exponential 0 hr (-u))
      (gradientFourL hr (ThirdSobolevAlgebra.exponential 0 hr u)),
    gradientFourL_ae hr (ThirdSobolevAlgebra.exponential 0 hr u)] with x ha hR hL hG hD
  intro i
  exact congrArg (fun D : CoefficientFiber rank => D i) ha |>.trans
    ((congrArg₂ (· + ·) (hR i) (hG i)).trans
      (congrArg₂ (· + ·) (congrArg (· * value (ball (0 : Domain) r)
        (ThirdSobolevAlgebra.exponential 0 hr u) x) (hL i))
        (congrArg (value (ball (0 : Domain) r)
          (ThirdSobolevAlgebra.exponential 0 hr (-u)) x * ·)
          (congrArg (fun D : CoefficientFiber rank => D i) hD))))

theorem fourToTwo_gaugeFlux (a : Coefficient rank r) (u : Strong rank r) :
    FiniteMeasureLp.fourToTwo μₓ (gaugeFlux hr a u) = NonlinearCoulombWeakConstraint.gaugeFlux hr a u := by
  apply Lp.ext
  filter_upwards [FiniteMeasureLp.fourToTwo_ae μₓ (gaugeFlux hr a u),gaugeFlux_ae hr a u,
    NonlinearCoulombWeakConstraint.gaugeFlux_ae hr a u] with x hl h4 h2
  apply PiLp.ext
  intro i
  exact (congrArg (fun D : CoefficientFiber rank => D i) hl).trans ((h4 i).trans (h2 i).symm)

theorem gaugeFlux_continuous :
    Continuous (fun z : Coefficient rank r × Strong rank r => gaugeFlux hr z.1 z.2) := by
  have hT : Continuous (fun z : Coefficient rank r × Strong rank r =>
      ThirdSobolevAlgebra.exponential 0 hr (-z.2)) :=
    (ThirdSobolevAlgebra.exponential_contDiff (rank := rank) 0 hr (n := 1)).continuous.comp continuous_snd.neg
  have hS : Continuous (fun z : Coefficient rank r × Strong rank r =>
      ThirdSobolevAlgebra.exponential 0 hr z.2) :=
    (ThirdSobolevAlgebra.exponential_contDiff (rank := rank) 0 hr (n := 1)).continuous.comp continuous_snd
  exact (((rightL (rank := rank) hr).continuous.comp hS).clm_apply
    (((leftL (rank := rank) hr).continuous.comp hT).clm_apply continuous_fst)).add
      (((leftL (rank := rank) hr).continuous.comp hT).clm_apply ((gradientFourL hr).continuous.comp hS))

@[simp] theorem gaugeFlux_zero (a : Coefficient rank r) : gaugeFlux hr a 0 = a := by
  apply Lp.ext
  filter_upwards [gaugeFlux_ae hr a 0,ThirdSobolevAlgebra.unit_ae (rank := rank) (0 : Domain) (r := r),
    Lp.coeFn_zero (E := CoefficientFiber rank) (p := (3 : ℝ≥0∞)) (μ := μₓ)] with x hf h1 h0
  apply PiLp.ext
  intro i
  have h := hf i
  simp only [neg_zero,ThirdSobolevAlgebra.exponential_zero] at h
  rw [h1] at h
  have hg : gradient (ball (0 : Domain) r) (ThirdSobolevAlgebra.unit (rank := rank) 0) = 0 :=
    ThirdSobolevExt.gradient_constant _ _
  rw [hg,h0] at h
  simpa only [Pi.zero_apply,PiLp.zero_apply,one_mul,mul_one,mul_zero,add_zero] using h

/-- Actual strict L4 margins persist near the actual base pair. -/
theorem eventually_norm_lt (a : Coefficient rank r) {ρ : ℝ} (ha : ‖a‖ < ρ) :
    ∀ᶠ z : Coefficient rank r × Strong rank r in 𝓝 (a,0), ‖gaugeFlux hr z.1 z.2‖ < ρ := by
  have ho : IsOpen {z : Coefficient rank r × Strong rank r | ‖gaugeFlux hr z.1 z.2‖ < ρ} :=
    isOpen_lt (gaugeFlux_continuous hr).norm continuous_const
  exact ho.mem_nhds (by simpa only [Set.mem_ofPred_eq,gaugeFlux_zero] using ha)

/-- The L4 realization of the same actual joint Neumann flux. -/
def jointFlux (a : Coefficient rank r) (q : ParametricCoulombNeumann.Joint rank hr) :
    Coefficient rank r :=
  gaugeFlux hr (a + ParametricCoulombNeumann.coefficient hr q)
    (ParametricCoulombNeumann.potential hr q)

theorem fourToTwo_jointFlux (a : Coefficient rank r) (q : ParametricCoulombNeumann.Joint rank hr) :
    FiniteMeasureLp.fourToTwo μₓ (jointFlux hr a q) = ParametricCoulombNeumann.gaugeFlux hr a q :=
  (fourToTwo_gaugeFlux hr _ _).trans (ParametricCoulombNeumann.gaugeFlux_eq hr a q).symm

theorem jointFlux_continuous (a : Coefficient rank r) : Continuous (jointFlux hr a) := by
  have hc : Continuous (fun q : ParametricCoulombNeumann.Joint rank hr =>
      a + ParametricCoulombNeumann.coefficient hr q) :=
    continuous_const.add (ParametricCoulombNeumann.coefficient (rank := rank) hr).continuous
  have hu : Continuous (fun q : ParametricCoulombNeumann.Joint rank hr =>
      ParametricCoulombNeumann.potential hr q) :=
    (ParametricCoulombNeumann.potential (rank := rank) hr).continuous
  have hp := hc.prodMk hu
  have ht := (gaugeFlux_continuous (rank := rank) hr).comp hp
  exact ht

@[simp] theorem jointFlux_zero (a : Coefficient rank r) : jointFlux hr a 0 = a := by
  simp only [jointFlux,map_zero,add_zero,gaugeFlux_zero]

/-- Strict norm margins persist for the actual joint flux at zero
perturbation and zero Neumann gauge parameter. -/
theorem eventually_joint_norm_lt (a : Coefficient rank r) {ρ : ℝ} (ha : ‖a‖ < ρ) :
    ∀ᶠ q : ParametricCoulombNeumann.Joint rank hr in 𝓝 0, ‖jointFlux hr a q‖ < ρ := by
  have ho : IsOpen {q : ParametricCoulombNeumann.Joint rank hr | ‖jointFlux hr a q‖ < ρ} :=
    isOpen_lt (jointFlux_continuous hr a).norm continuous_const
  exact ho.mem_nhds (by simpa only [Set.mem_ofPred_eq,jointFlux_zero] using ha)

end
end YangMillsUniqueness.Spatial.CoulombFluxFour
