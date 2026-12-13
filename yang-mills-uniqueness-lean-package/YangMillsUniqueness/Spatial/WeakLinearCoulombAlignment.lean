import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.Tactic.NoncommRing

/-!
# Initial alignment using only linear Sobolev tests

For skew-symmetric connection coefficients, the two mean terms in the
relative-gauge equation vanish by testing with constant left and right
multiples of the relative gauge. Their Sobolev admissibility is proved
from the distributional gradient by continuous-linear-map transport.
No nonlinear Sobolev product rule is assumed in the final theorem.
-/

namespace YangMillsUniqueness.Spatial
noncomputable section
open MeasureTheory WithLp Set Filter
open Geometry
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000

namespace WeakCoulombAlignment
variable {rank : ℕ}
local notation "⟪" x ", " y "⟫" => inner ℝ x y
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Apply a fixed fibre linear map to each gradient component. -/
def mapCoefficients (L : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (D : CoefficientFiber rank) : CoefficientFiber rank := toLp 2 (fun i => L (D i))

@[simp] theorem mapCoefficients_apply (L : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (D : CoefficientFiber rank) (i : Fin 4) : mapCoefficients L D i = L (D i) := rfl

theorem norm_mapCoefficients_le (L : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (D : CoefficientFiber rank) : ‖mapCoefficients L D‖ ≤ ‖L‖ * ‖D‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mapCoefficients_apply, mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (L.le_opNorm (D i))

private def mapCoefficientsLinear (L : MatrixFiber rank →L[ℝ] MatrixFiber rank) :
    CoefficientFiber rank →ₗ[ℝ] CoefficientFiber rank where
  toFun := mapCoefficients L
  map_add' a b := by ext i; simp
  map_smul' r a := by ext i; simp

def mapCoefficientsCLM (L : MatrixFiber rank →L[ℝ] MatrixFiber rank) :
    CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  (mapCoefficientsLinear L).mkContinuous ‖L‖ (norm_mapCoefficients_le L)

@[simp] theorem mapCoefficientsCLM_apply (L : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (D : CoefficientFiber rank) : mapCoefficientsCLM L D = mapCoefficients L D := rfl

/-- Distributional derivatives commute with a fixed continuous linear map.
The proof transports each Bochner test integral, including integrability. -/
theorem WeakGradient.map (U : Set Domain) {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank} (h : WeakGradient U q D)
    (L : MatrixFiber rank →L[ℝ] MatrixFiber rank) :
    WeakGradient U (fun x => L (q x)) (fun x => mapCoefficients L (D x)) := by
  intro φ hφ hs hu i
  obtain ⟨hl, hr, he⟩ := h φ hφ hs hu i
  have hl' := L.integrable_comp hl
  have hr' := L.integrable_comp hr
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_smul] using hl'
  · simpa only [map_smul, mapCoefficients_apply] using hr'
  · calc
      (∫ x, testDerivative φ x i • L (q x) ∂domainMeasure U) =
          L (∫ x, testDerivative φ x i • q x ∂domainMeasure U) := by
            simpa only [map_smul] using L.integral_comp_comm hl
      _ = L (-(∫ x, φ x • D x i ∂domainMeasure U)) := congrArg L he
      _ = -(∫ x, φ x • mapCoefficients L (D x) i ∂domainMeasure U) := by
        rw [map_neg]
        congr 1
        symm
        simpa only [map_smul, mapCoefficients_apply] using L.integral_comp_comm hr

/-- The entire W1,2 test admissibility follows from linear transport. -/
theorem SobolevTest.map (U : Set Domain) {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank} (h : SobolevTest U q D)
    (L : MatrixFiber rank →L[ℝ] MatrixFiber rank) :
    SobolevTest U (fun x => L (q x)) (fun x => mapCoefficients L (D x)) where
  function_memLp := h.function_memLp.continuousLinearMap_comp L
  gradient_memLp := h.gradient_memLp.continuousLinearMap_comp (mapCoefficientsCLM L)
  weak_gradient := h.weak_gradient.map U L

/-- The first mean-cancellation test: c-transpose times q. -/
def meanLeftMap (c : MatrixFiber rank) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  Reuse.realMultiplication (MatrixFiber.transpose c)
/-- The second mean-cancellation test: q times c-transpose. -/
def meanRightMap (c : MatrixFiber rank) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  Reuse.realMultiplication.flip (MatrixFiber.transpose c)

@[simp] theorem meanLeftMap_apply (c q : MatrixFiber rank) :
    meanLeftMap c q = MatrixFiber.transpose c * q := rfl
@[simp] theorem meanRightMap_apply (c q : MatrixFiber rank) :
    meanRightMap c q = q * MatrixFiber.transpose c := rfl

/-- Exact mean-subtracted gauge identity for actual skew matrices. -/
theorem pointwise_mean_testing_identity (q c v d a₁ a₂ : MatrixFiber rank)
    (hv : v = q - c) (hd : d = q * a₂ - a₁ * q)
    (hs₁ : MatrixFiber.transpose a₁ = -a₁) (hs₂ : MatrixFiber.transpose a₂ = -a₂) :
    ⟪d, d⟫ = ⟪d, MatrixFiber.transpose a₁ * v - v * MatrixFiber.transpose a₂⟫ +
      ⟪a₂, meanLeftMap c d⟫ - ⟪a₁, meanRightMap c d⟫ := by
  have he : d = (MatrixFiber.transpose a₁ * v - v * MatrixFiber.transpose a₂) +
      c * a₂ - a₁ * c := by
    rw [hv, hd, hs₁, hs₂]
    noncomm_ring
  conv_lhs => rhs; rw [he]
  have hl : ⟪d, c * a₂⟫ = ⟪a₂, meanLeftMap c d⟫ := by
    calc
      ⟪d, c * a₂⟫ = ⟪c * a₂, d⟫ := real_inner_comm _ _
      _ = _ := MatrixFiber.inner_mul_left c a₂ d
  have hr : ⟪d, a₁ * c⟫ = ⟪a₁, meanRightMap c d⟫ := by
    calc
      ⟪d, a₁ * c⟫ = ⟪a₁ * c, d⟫ := real_inner_comm _ _
      _ = _ := MatrixFiber.inner_mul_right a₁ c d
  rw [inner_sub_right, inner_add_right, hl, hr]

theorem coefficient_mean_testing_identity
    (q c v : MatrixFiber rank) (D A₁ A₂ : CoefficientFiber rank)
    (hv : v = q - c) (hD : ∀ i, D i = q * A₂ i - A₁ i * q)
    (hs₁ : ∀ i, MatrixFiber.transpose (A₁ i) = -A₁ i)
    (hs₂ : ∀ i, MatrixFiber.transpose (A₂ i) = -A₂ i) :
    ⟪D, D⟫ =
      ⟪D, CoefficientFiber.adjointLeft A₁ v - CoefficientFiber.adjointRight A₂ v⟫ +
      ⟪A₂, mapCoefficients (meanLeftMap c) D⟫ -
      ⟪A₁, mapCoefficients (meanRightMap c) D⟫ := by
  simp only [PiLp.inner_apply, PiLp.sub_apply, CoefficientFiber.adjointLeft_apply,
    CoefficientFiber.adjointRight_apply, mapCoefficients_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact pointwise_mean_testing_identity q c v (D i) (A₁ i) (A₂ i) hv (hD i) (hs₁ i) (hs₂ i)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Integrability of the actual pairing of two square-integrable fields. -/
theorem integrable_inner_of_memLp_two {f g : X → CoefficientFiber rank}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  have h := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  apply h.congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

/-- Energy identity from the linear mean-cancellation tests. -/
theorem integral_mean_testing_identity
    (q : X → MatrixFiber rank) (c : MatrixFiber rank)
    (D : Lp (CoefficientFiber rank) 2 μ)
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 μ) (v : Lp (MatrixFiber rank) 4 μ)
    (hv : v =ᵐ[μ] fun x => q x - c)
    (hD : ∀ᵐ x ∂μ, ∀ i, D x i = q x * A₂ x i - A₁ x i * q x)
    (hs₁ : ∀ᵐ x ∂μ, ∀ i, MatrixFiber.transpose (A₁ x i) = -A₁ x i)
    (hs₂ : ∀ᵐ x ∂μ, ∀ i, MatrixFiber.transpose (A₂ x i) = -A₂ x i)
    (hL : Integrable (fun x => ⟪A₂ x, mapCoefficients (meanLeftMap c) (D x)⟫) μ)
    (hR : Integrable (fun x => ⟪A₁ x, mapCoefficients (meanRightMap c) (D x)⟫) μ)
    (hleft : (∫ x, ⟪A₂ x, mapCoefficients (meanLeftMap c) (D x)⟫ ∂μ) = 0)
    (hright : (∫ x, ⟪A₁ x, mapCoefficients (meanRightMap c) (D x)⟫ ∂μ) = 0) :
    ‖D‖ ^ 2 = ⟪D, forcing μ A₁ A₂ v⟫ := by
  have heq : (fun x => ⟪D x, D x⟫) =ᵐ[μ] fun x =>
      ⟪D x, forcing μ A₁ A₂ v x⟫ +
        ⟪A₂ x, mapCoefficients (meanLeftMap c) (D x)⟫ -
        ⟪A₁ x, mapCoefficients (meanRightMap c) (D x)⟫ := by
    filter_upwards [hD, forcing_ae μ A₁ A₂ v, hv, hs₁, hs₂] with x hd hf hvx h1 h2
    rw [hf]
    exact coefficient_mean_testing_identity (q x) c (v x) (D x) (A₁ x) (A₂ x) hvx hd h1 h2
  have hs := integral_sub ((L2.integrable_inner D (forcing μ A₁ A₂ v)).add hL) hR
  simp only [Pi.add_apply] at hs
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, integral_congr_ae heq, hs,
    integral_add (L2.integrable_inner D (forcing μ A₁ A₂ v)) hL, hleft, hright,
    add_zero, sub_zero]

/-- Initial small-gauge alignment with the linear test functions fully
constructed. Remaining analytic premises are actual W1,2 weak-gradient
membership, normal Coulomb weak identities, and critical Poincare--Sobolev.
No nonlinear product rule or integral energy bound is assumed. -/
theorem mean_alignment_of_linear_coulomb_tests
    (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (q : Domain → MatrixFiber rank)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (v : Lp (MatrixFiber rank) 4 (domainMeasure U))
    (hq : SobolevTest U q D)
    (hv : v =ᵐ[domainMeasure U] fun x => q x - spatialMean U q)
    (hrelative : ∀ᵐ x ∂domainMeasure U, ∀ i,
      D x i = q x * A₂ x i - A₁ x i * q x)
    (hs₁ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₁ x i) = -A₁ x i)
    (hs₂ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₂ x i) = -A₂ x i)
    (hC₁ : WeakNormalCoulomb U A₁) (hC₂ : WeakNormalCoulomb U A₂)
    {C : ℝ} (hPS : CriticalPoincareSobolev (rank := rank) U C)
    (hsmall : C * (‖A₁‖ + ‖A₂‖) < 1)
    {G : Set (MatrixFiber rank)} (hG : ∀ᵐ x ∂domainMeasure U, q x ∈ G)
    (hμ : domainMeasure U ≠ 0) :
    D = 0 ∧ q =ᵐ[domainMeasure U] (fun _ => spatialMean U q) ∧ spatialMean U q ∈ G := by
  let c := spatialMean U q
  have hleftTest := hq.map U (meanLeftMap c)
  have hrightTest := hq.map U (meanRightMap c)
  have hA₁₂ : MemLp A₁ 2 (domainMeasure U) := (Lp.memLp A₁).mono_exponent (by norm_num)
  have hA₂₂ : MemLp A₂ 2 (domainMeasure U) := (Lp.memLp A₂).mono_exponent (by norm_num)
  have hL := integrable_inner_of_memLp_two (domainMeasure U) hA₂₂ hleftTest.gradient_memLp
  have hR := integrable_inner_of_memLp_two (domainMeasure U) hA₁₂ hrightTest.gradient_memLp
  have hl := hC₂ _ _ hleftTest hL
  have hr := hC₁ _ _ hrightTest hR
  have hid := integral_mean_testing_identity (domainMeasure U) q c D A₁ A₂ v
    hv hrelative hs₁ hs₂ hL hR hl hr
  have hps := hPS q D v hq.function_memLp
    (hq.function_memLp.integrable (by norm_num)) hq.weak_gradient hv
  have hb : ‖D‖ ^ 2 ≤ (C * (‖A₁‖ + ‖A₂‖)) * ‖D‖ ^ 2 := by
    calc
      ‖D‖ ^ 2 = ⟪D, forcing (domainMeasure U) A₁ A₂ v⟫ := hid
      _ ≤ ‖D‖ * ‖forcing (domainMeasure U) A₁ A₂ v‖ := real_inner_le_norm _ _
      _ ≤ ‖D‖ * ((‖A₁‖ + ‖A₂‖) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_forcing_le (domainMeasure U) A₁ A₂ v) (norm_nonneg _)
      _ ≤ ‖D‖ * ((‖A₁‖ + ‖A₂‖) * (C * ‖D‖)) := by gcongr
      _ = _ := by ring
  have hz : ‖D‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖D‖]
  have hDz : D = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hvn : ‖v‖ ≤ 0 := by simpa [hDz] using hps
  have hvz : v = 0 := norm_eq_zero.mp (le_antisymm hvn (norm_nonneg v))
  have hva : v =ᵐ[domainMeasure U] (fun _ => 0) := by
    rw [hvz]
    filter_upwards [Lp.coeFn_zero (E := MatrixFiber rank) (p := 4) (μ := domainMeasure U)] with x hx
    exact hx
  have he : q =ᵐ[domainMeasure U] (fun _ => spatialMean U q) := by
    filter_upwards [hv, hva] with x hx hzx
    exact sub_eq_zero.mp (hx.symm.trans hzx)
  exact ⟨hDz, he, constant_mem_of_ae_mem (domainMeasure U) q (spatialMean U q) hμ hG he⟩

end WeakCoulombAlignment
end
end YangMillsUniqueness.Spatial
