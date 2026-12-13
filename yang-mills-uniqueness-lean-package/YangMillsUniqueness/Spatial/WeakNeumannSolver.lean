import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# A small-connection weak Neumann solver

The coefficient perturbation is the actual matrix commutator, promoted
from L4 by L4 to L2 using Holder. On a complete real Hilbert model with
isometric gradient map and a bounded L4 value map, the resulting weak
bilinear form is proved coercive. Mathlib's Lax--Milgram theorem then
constructs a unique solution for every L2 forcing field.

The functional theorem does not assume a solution, an inverse operator,
or the coercivity conclusion. Its remaining spatial input is a complete
Hilbert realization of the mean-zero weak Sobolev space and its critical
Poincare--Sobolev estimate. The last theorem identifies the produced
solution with actual distributional derivatives and zero spatial mean
when these realization properties of the model have been supplied.
It does not assert that an arbitrary model contains every Sobolev test.
-/

namespace YangMillsUniqueness.Spatial.WeakNeumannSolver

noncomputable section
open MeasureTheory WithLp Geometry
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num

variable {rank : ℕ}

/-- Pointwise commutator of a connection coefficient array and a matrix. -/
def coefficientBracket (a : CoefficientFiber rank) (v : MatrixFiber rank) :
    CoefficientFiber rank := toLp 2 (fun i => ⁅a i, v⁆)

@[simp] theorem coefficientBracket_apply (a : CoefficientFiber rank)
    (v : MatrixFiber rank) (i : Fin 4) : coefficientBracket a v i = ⁅a i, v⁆ := rfl

theorem norm_coefficientBracket_le (a : CoefficientFiber rank) (v : MatrixFiber rank) :
    ‖coefficientBracket a v‖ ≤ 2 * ‖a‖ * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    (∑ i, ‖coefficientBracket a v i‖ ^ 2) ≤ ∑ i, (2 * ‖a i‖ * ‖v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (Reuse.LpCommutator.norm_commutator_le (a i) v)
    _ = (2 * ‖a‖ * ‖v‖) ^ 2 := by
      simp only [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum,
        ← PiLp.norm_sq_eq_of_L2]

private def coefficientBracketLinear :
    CoefficientFiber rank →ₗ[ℝ] MatrixFiber rank →ₗ[ℝ] CoefficientFiber rank :=
  LinearMap.mk₂ ℝ coefficientBracket
    (by intro a b v; ext i; simp [Ring.lie_def, add_mul, mul_add]; abel)
    (by intro r a v; ext i; simp only [coefficientBracket_apply, PiLp.smul_apply,
      Ring.lie_def, Reuse.real_smul_mul, Reuse.mul_real_smul, smul_sub])
    (by intro a v w; ext i; simp [Ring.lie_def, add_mul, mul_add]; abel)
    (by intro r a v; ext i; simp only [coefficientBracket_apply, PiLp.smul_apply,
      Ring.lie_def, Reuse.real_smul_mul, Reuse.mul_real_smul, smul_sub])

/-- The actual coefficient commutator as a bounded bilinear map. -/
def coefficientBracketBilin :
    CoefficientFiber rank →L[ℝ] MatrixFiber rank →L[ℝ] CoefficientFiber rank :=
  coefficientBracketLinear.mkContinuous₂ 2 norm_coefficientBracket_le

@[simp] theorem coefficientBracketBilin_apply (a : CoefficientFiber rank)
    (v : MatrixFiber rank) : coefficientBracketBilin a v = coefficientBracket a v := rfl

theorem norm_coefficientBracketBilin_le : ‖coefficientBracketBilin (rank := rank)‖ ≤ 2 :=
  coefficientBracketLinear.mkContinuous₂_norm_le (by norm_num) norm_coefficientBracket_le

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The commutator acts from two actual L4 spaces to L2. -/
def bracketL : Lp (CoefficientFiber rank) 4 μ →L[ℝ]
    Lp (MatrixFiber rank) 4 μ →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
  coefficientBracketBilin.holderL μ 4 4 2

theorem bracketL_ae (a : Lp (CoefficientFiber rank) 4 μ)
    (v : Lp (MatrixFiber rank) 4 μ) :
    bracketL μ a v =ᵐ[μ] fun x => coefficientBracket (a x) (v x) :=
  coefficientBracketBilin.coeFn_holder a v

theorem norm_bracketL_le (a : Lp (CoefficientFiber rank) 4 μ)
    (v : Lp (MatrixFiber rank) 4 μ) :
    ‖bracketL μ a v‖ ≤ 2 * ‖a‖ * ‖v‖ := by
  exact (coefficientBracketBilin.norm_holder_apply_apply_le (r := (2 : ℝ≥0∞)) a v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right norm_coefficientBracketBilin_le (norm_nonneg a)) (norm_nonneg v))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The weak form `<dξ,dφ> + <[a,ξ],dφ>`. -/
def weakForm (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (d.toContinuousLinearMap + (bracketL μ a).comp J)
    d.toContinuousLinearMap

@[simp] theorem weakForm_apply (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) (ξ φ : V) :
    weakForm μ d J a ξ φ = inner ℝ (d ξ) (d φ) + inner ℝ (bracketL μ a (J ξ)) (d φ) := by
  simp [weakForm]

/-- Quantitative coercivity from the actual L4 commutator bound and the
critical value estimate. The constant is `1 - 2*C*‖a‖`. -/
theorem coercivity_bound (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) {C : ℝ}
    (hPS : ∀ ξ, ‖J ξ‖ ≤ C * ‖ξ‖) (ξ : V) :
    (1 - 2 * C * ‖a‖) * ‖ξ‖ * ‖ξ‖ ≤ weakForm μ d J a ξ ξ := by
  have hb : ‖bracketL μ a (J ξ)‖ ≤ (2 * C * ‖a‖) * ‖ξ‖ := by
    calc
      ‖bracketL μ a (J ξ)‖ ≤ 2 * ‖a‖ * ‖J ξ‖ := norm_bracketL_le μ a (J ξ)
      _ ≤ 2 * ‖a‖ * (C * ‖ξ‖) := mul_le_mul_of_nonneg_left (hPS ξ) (by positivity)
      _ = _ := by ring
  have hi := (abs_le.mp (abs_real_inner_le_norm (bracketL μ a (J ξ)) (d ξ))).1
  rw [d.norm_map] at hi
  have hm := mul_le_mul_of_nonneg_right hb (norm_nonneg ξ)
  rw [weakForm_apply, d.inner_map_map, real_inner_self_eq_norm_sq]
  nlinarith

theorem weakForm_isCoercive (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) {C : ℝ}
    (hPS : ∀ ξ, ‖J ξ‖ ≤ C * ‖ξ‖) (hsmall : 2 * C * ‖a‖ < 1) :
    IsCoercive (weakForm μ d J a) :=
  ⟨1 - 2 * C * ‖a‖, sub_pos.mpr hsmall, coercivity_bound μ d J a hPS⟩

/-- A weak solution satisfies every test in the chosen Hilbert model. -/
def IsSolution (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) (B : Lp (CoefficientFiber rank) 2 μ) (ξ : V) : Prop :=
  ∀ φ : V, weakForm μ d J a ξ φ = -inner ℝ B (d φ)

/-- Lax--Milgram constructs the solution; neither a solution nor an inverse
operator is among the hypotheses. -/
theorem exists_unique_solution [CompleteSpace V]
    (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) (B : Lp (CoefficientFiber rank) 2 μ) {C : ℝ}
    (hPS : ∀ ξ, ‖J ξ‖ ≤ C * ‖ξ‖) (hsmall : 2 * C * ‖a‖ < 1) :
    ∃! ξ : V, IsSolution μ d J a B ξ := by
  let hc := weakForm_isCoercive μ d J a hPS hsmall
  let l : V →L[ℝ] ℝ := -((innerSL ℝ B).comp d.toContinuousLinearMap)
  let f : V := (InnerProductSpace.toDual ℝ V).symm l
  let ξ : V := hc.continuousLinearEquivOfBilin.symm f
  have hξ : hc.continuousLinearEquivOfBilin ξ = f := hc.continuousLinearEquivOfBilin.apply_symm_apply f
  have hf (φ : V) : inner ℝ f φ = -inner ℝ B (d φ) := by
    simp [f, l, InnerProductSpace.toDual_symm_apply]
  refine ⟨ξ, ?_, ?_⟩
  · intro φ
    rw [← hc.continuousLinearEquivOfBilin_apply, hξ, hf]
  · intro ζ hζ
    apply hc.continuousLinearEquivOfBilin.injective
    rw [hξ]
    apply ext_inner_right ℝ
    intro φ
    rw [hc.continuousLinearEquivOfBilin_apply, hf]
    exact hζ φ

/-- The forcing estimate for the actual gradient norm of any weak solution. -/
theorem solution_gradient_bound
    (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) (B : Lp (CoefficientFiber rank) 2 μ) {C : ℝ}
    (hPS : ∀ ξ, ‖J ξ‖ ≤ C * ‖ξ‖) (hsmall : 2 * C * ‖a‖ < 1)
    {ξ : V} (hξ : IsSolution μ d J a B ξ) :
    ‖d ξ‖ ≤ ‖B‖ / (1 - 2 * C * ‖a‖) := by
  have hk : 0 < 1 - 2 * C * ‖a‖ := sub_pos.mpr hsmall
  have hb := coercivity_bound μ d J a hPS ξ
  rw [hξ ξ] at hb
  have hi := (abs_le.mp (abs_real_inner_le_norm B (d ξ))).1
  rw [d.norm_map] at hi ⊢
  have hquad : (1 - 2 * C * ‖a‖) * ‖ξ‖ * ‖ξ‖ ≤ ‖B‖ * ‖ξ‖ := by linarith
  by_cases hz : ‖ξ‖ = 0
  · rw [hz]
    exact div_nonneg (norm_nonneg _) hk.le
  · have hpos : 0 < ‖ξ‖ := (norm_nonneg ξ).lt_of_ne' hz
    have hlin := (mul_le_mul_iff_left₀ hpos).mp hquad
    exact (le_div_iff₀ hk).mpr (by simpa only [mul_comm] using hlin)

/-- Actual bounded linear solution operator, constructed using the proved
coercivity and the Riesz representation map. -/
def solutionOperator [CompleteSpace V]
    (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) {C : ℝ}
    (hPS : ∀ ξ, ‖J ξ‖ ≤ C * ‖ξ‖) (hsmall : 2 * C * ‖a‖ < 1) :
    Lp (CoefficientFiber rank) 2 μ →L[ℝ] V :=
  (weakForm_isCoercive μ d J a hPS hsmall).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (-((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) d.toContinuousLinearMap)))

theorem solutionOperator_isSolution [CompleteSpace V]
    (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) {C : ℝ}
    (hPS : ∀ ξ, ‖J ξ‖ ≤ C * ‖ξ‖) (hsmall : 2 * C * ‖a‖ < 1)
    (B : Lp (CoefficientFiber rank) 2 μ) :
    IsSolution μ d J a B (solutionOperator μ d J a hPS hsmall B) := by
  intro φ
  rw [← (weakForm_isCoercive μ d J a hPS hsmall).continuousLinearEquivOfBilin_apply]
  simp [solutionOperator, InnerProductSpace.toDual_symm_apply]

theorem solutionOperator_norm_le [CompleteSpace V]
    (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) {C : ℝ}
    (hPS : ∀ ξ, ‖J ξ‖ ≤ C * ‖ξ‖) (hsmall : 2 * C * ‖a‖ < 1) :
    ‖solutionOperator μ d J a hPS hsmall‖ ≤ (1 - 2 * C * ‖a‖)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr hsmall).le)
  intro B
  have hb := solution_gradient_bound μ d J a B hPS hsmall
    (solutionOperator_isSolution μ d J a hPS hsmall B)
  simpa only [d.norm_map, div_eq_mul_inv, mul_comm] using hb

/-- Product integrability in the literal spatial weak equation follows
from the already constructed Holder commutator. -/
theorem bracket_pairing_integrable (a : Lp (CoefficientFiber rank) 4 μ)
    (v : Lp (MatrixFiber rank) 4 μ) (D : Lp (CoefficientFiber rank) 2 μ) :
    Integrable (fun x => inner ℝ (coefficientBracket (a x) (v x)) (D x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (bracketL μ a v) D).congr
  filter_upwards [bracketL_ae μ a v] with x hx
  rw [hx]

theorem weakForm_eq_integrals
    (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 μ)
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) (ξ φ : V) :
    weakForm μ d J a ξ φ =
      (∫ x, inner ℝ (d ξ x) (d φ x) ∂μ) +
        ∫ x, inner ℝ (coefficientBracket (a x) (J ξ x)) (d φ x) ∂μ := by
  rw [weakForm_apply, L2.inner_def, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [bracketL_ae μ a (J ξ)] with x hx
  rw [hx]

open WeakCoulombAlignment

/-- Spatial realization of the functional solver. The maps must represent
actual weak gradients and have zero Bochner mean. Completeness of this
model and its coverage of the full mean-zero Sobolev space are separate
spatial construction tasks, not consequences claimed by this theorem.

Every integral is integrable by L2 membership or the proved Holder product.
Only tests represented in `V` are quantified. -/
theorem exists_meanZero_weak_solution [CompleteSpace V]
    (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (d : V →ₗᵢ[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (J : V →L[ℝ] Lp (MatrixFiber rank) 4 (domainMeasure U))
    (hgradient : ∀ ξ, WeakGradient U (J ξ) (d ξ))
    (hmean : ∀ ξ, (∫ x, J ξ x ∂domainMeasure U) = 0)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure U)) {C : ℝ}
    (hPS : ∀ ξ, ‖J ξ‖ ≤ C * ‖ξ‖) (hsmall : 2 * C * ‖a‖ < 1) :
    ∃ ξ : V, SobolevTest U (J ξ) (d ξ) ∧ spatialMean U (J ξ) = 0 ∧
      ‖d ξ‖ ≤ ‖B‖ / (1 - 2 * C * ‖a‖) ∧
      ∀ φ : V,
        (∫ x, inner ℝ (d ξ x) (d φ x) ∂domainMeasure U) +
            (∫ x, inner ℝ (coefficientBracket (a x) (J ξ x)) (d φ x) ∂domainMeasure U) =
          -(∫ x, inner ℝ (B x) (d φ x) ∂domainMeasure U) := by
  let ξ := solutionOperator (domainMeasure U) d J a hPS hsmall B
  have hξ := solutionOperator_isSolution (domainMeasure U) d J a hPS hsmall B
  refine ⟨ξ, ⟨(Lp.memLp (J ξ)).mono_exponent (by norm_num), Lp.memLp (d ξ), hgradient ξ⟩,
    ?_, solution_gradient_bound (domainMeasure U) d J a B hPS hsmall hξ, ?_⟩
  · simp only [spatialMean, hmean ξ, smul_zero]
  · intro φ
    rw [← weakForm_eq_integrals]
    exact (hξ φ).trans (by rw [L2.inner_def])

end
end YangMillsUniqueness.Spatial.WeakNeumannSolver
