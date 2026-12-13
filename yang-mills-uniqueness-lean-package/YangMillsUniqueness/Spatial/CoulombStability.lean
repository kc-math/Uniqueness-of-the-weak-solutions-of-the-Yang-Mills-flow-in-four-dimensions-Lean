import YangMillsUniqueness.Spatial.CompactGroupAlignment
import YangMillsUniqueness.Geometry.MinimizingRotation

/-!
# Forced static Coulomb alignment and stability

The relative weak-gradient equation has an actual L2 error field `R`.
The linear mean-subtraction tests derive the energy identity including
`inner D R`. Holder, critical Poincare--Sobolev, and strict smallness then
give the quantitative gradient stability bound. Neither this energy
identity nor the stability inequality is assumed.

The geometric relative-gauge equation, weak normal Coulomb identities,
and domain Poincare--Sobolev inequality remain explicit inputs. This
module does not itself construct time-dependent weak gauges.
-/

namespace YangMillsUniqueness.Spatial
noncomputable section
open MeasureTheory WithLp Set Filter Geometry
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000

namespace CoulombStability
open WeakCoulombAlignment
variable {rank : ℕ}
local notation "⟪" x ", " y "⟫" => inner ℝ x y
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The error contribution in the genuine pointwise mean-testing identity. -/
theorem pointwise_forced_mean_testing_identity (q c v d r a₁ a₂ : MatrixFiber rank)
    (hv : v = q - c) (hd : d = q * a₂ - a₁ * q + r)
    (hs₁ : MatrixFiber.transpose a₁ = -a₁) (hs₂ : MatrixFiber.transpose a₂ = -a₂) :
    ⟪d, d⟫ = ⟪d, MatrixFiber.transpose a₁ * v - v * MatrixFiber.transpose a₂⟫ +
      ⟪a₂, meanLeftMap c d⟫ - ⟪a₁, meanRightMap c d⟫ + ⟪d, r⟫ := by
  have he : d = (MatrixFiber.transpose a₁ * v - v * MatrixFiber.transpose a₂) +
      c * a₂ - a₁ * c + r := by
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
  rw [inner_add_right, inner_sub_right, inner_add_right, hl, hr]

/-- Sum the actual Frobenius pairings over the Euclidean coordinate index. -/
theorem coefficient_forced_mean_testing_identity
    (q c v : MatrixFiber rank) (D R A₁ A₂ : CoefficientFiber rank)
    (hv : v = q - c) (hD : ∀ i, D i = q * A₂ i - A₁ i * q + R i)
    (hs₁ : ∀ i, MatrixFiber.transpose (A₁ i) = -A₁ i)
    (hs₂ : ∀ i, MatrixFiber.transpose (A₂ i) = -A₂ i) :
    ⟪D, D⟫ =
      ⟪D, CoefficientFiber.adjointLeft A₁ v - CoefficientFiber.adjointRight A₂ v⟫ +
      ⟪A₂, mapCoefficients (meanLeftMap c) D⟫ -
      ⟪A₁, mapCoefficients (meanRightMap c) D⟫ + ⟪D, R⟫ := by
  simp only [PiLp.inner_apply, PiLp.sub_apply, CoefficientFiber.adjointLeft_apply,
    CoefficientFiber.adjointRight_apply, mapCoefficients_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact pointwise_forced_mean_testing_identity q c v (D i) (R i) (A₁ i) (A₂ i)
    hv (hD i) (hs₁ i) (hs₂ i)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Integrate the forced identity. All three scalar pairings are genuinely
integrable; the residual is an actual L2 field. -/
theorem integral_forced_mean_testing_identity
    (q : X → MatrixFiber rank) (c : MatrixFiber rank)
    (D R : Lp (CoefficientFiber rank) 2 μ)
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 μ) (v : Lp (MatrixFiber rank) 4 μ)
    (hv : v =ᵐ[μ] fun x => q x - c)
    (hD : ∀ᵐ x ∂μ, ∀ i, D x i = q x * A₂ x i - A₁ x i * q x + R x i)
    (hs₁ : ∀ᵐ x ∂μ, ∀ i, MatrixFiber.transpose (A₁ x i) = -A₁ x i)
    (hs₂ : ∀ᵐ x ∂μ, ∀ i, MatrixFiber.transpose (A₂ x i) = -A₂ x i)
    (hL : Integrable (fun x => ⟪A₂ x, mapCoefficients (meanLeftMap c) (D x)⟫) μ)
    (hR : Integrable (fun x => ⟪A₁ x, mapCoefficients (meanRightMap c) (D x)⟫) μ)
    (hleft : (∫ x, ⟪A₂ x, mapCoefficients (meanLeftMap c) (D x)⟫ ∂μ) = 0)
    (hright : (∫ x, ⟪A₁ x, mapCoefficients (meanRightMap c) (D x)⟫ ∂μ) = 0) :
    ‖D‖ ^ 2 = ⟪D, forcing μ A₁ A₂ v⟫ + ⟪D, R⟫ := by
  have heq : (fun x => ⟪D x, D x⟫) =ᵐ[μ] fun x =>
      (⟪D x, forcing μ A₁ A₂ v x⟫ +
        ⟪A₂ x, mapCoefficients (meanLeftMap c) (D x)⟫ -
        ⟪A₁ x, mapCoefficients (meanRightMap c) (D x)⟫) + ⟪D x, R x⟫ := by
    filter_upwards [hD, forcing_ae μ A₁ A₂ v, hv, hs₁, hs₂] with x hd hf hvx h1 h2
    rw [hf]
    exact coefficient_forced_mean_testing_identity (q x) c (v x) (D x) (R x)
      (A₁ x) (A₂ x) hvx hd h1 h2
  have hf := L2.integrable_inner (𝕜 := ℝ) D (forcing μ A₁ A₂ v)
  have hs := integral_sub (hf.add hL) hR
  have ha := integral_add ((hf.add hL).sub hR) (L2.integrable_inner D R)
  simp only [Pi.add_apply, Pi.sub_apply] at hs ha
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, L2.inner_def,
    integral_congr_ae heq, ha, hs, integral_add hf hL, hleft, hright, add_zero, sub_zero]

/-- Linear W1,2 tests are constructed from the actual weak gradient; normal
Coulomb cancels the two mean terms and leaves precisely the residual pairing. -/
theorem energy_identity_of_forced_linear_coulomb_tests
    (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (q : Domain → MatrixFiber rank)
    (D R : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (v : Lp (MatrixFiber rank) 4 (domainMeasure U))
    (hq : SobolevTest U q D)
    (hv : v =ᵐ[domainMeasure U] fun x => q x - spatialMean U q)
    (hrelative : ∀ᵐ x ∂domainMeasure U, ∀ i,
      D x i = q x * A₂ x i - A₁ x i * q x + R x i)
    (hs₁ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₁ x i) = -A₁ x i)
    (hs₂ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₂ x i) = -A₂ x i)
    (hC₁ : WeakNormalCoulomb U A₁) (hC₂ : WeakNormalCoulomb U A₂) :
    ‖D‖ ^ 2 = ⟪D, forcing (domainMeasure U) A₁ A₂ v⟫ + ⟪D, R⟫ := by
  let c := spatialMean U q
  have hleftTest := hq.map U (meanLeftMap c)
  have hrightTest := hq.map U (meanRightMap c)
  have hA₁₂ : MemLp A₁ 2 (domainMeasure U) := (Lp.memLp A₁).mono_exponent (by norm_num)
  have hA₂₂ : MemLp A₂ 2 (domainMeasure U) := (Lp.memLp A₂).mono_exponent (by norm_num)
  have hL := integrable_inner_of_memLp_two (domainMeasure U) hA₂₂ hleftTest.gradient_memLp
  have hR := integrable_inner_of_memLp_two (domainMeasure U) hA₁₂ hrightTest.gradient_memLp
  exact integral_forced_mean_testing_identity (domainMeasure U) q c D R A₁ A₂ v
    hv hrelative hs₁ hs₂ hL hR (hC₂ _ _ hleftTest hL) (hC₁ _ _ hrightTest hR)

/-- Quantitative static gauge stability under a genuine L2 residual. The
energy identity is proved internally by the admissible linear Coulomb tests. -/
theorem norm_gradient_le_residual_of_linear_coulomb_tests
    (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (q : Domain → MatrixFiber rank)
    (D R : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (v : Lp (MatrixFiber rank) 4 (domainMeasure U))
    (hq : SobolevTest U q D)
    (hv : v =ᵐ[domainMeasure U] fun x => q x - spatialMean U q)
    (hrelative : ∀ᵐ x ∂domainMeasure U, ∀ i,
      D x i = q x * A₂ x i - A₁ x i * q x + R x i)
    (hs₁ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₁ x i) = -A₁ x i)
    (hs₂ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₂ x i) = -A₂ x i)
    (hC₁ : WeakNormalCoulomb U A₁) (hC₂ : WeakNormalCoulomb U A₂)
    {C : ℝ} (hPS : CriticalPoincareSobolev (rank := rank) U C)
    (hsmall : C * (‖A₁‖ + ‖A₂‖) < 1) :
    ‖D‖ ≤ ‖R‖ / (1 - C * (‖A₁‖ + ‖A₂‖)) := by
  have hid := energy_identity_of_forced_linear_coulomb_tests U q D R A₁ A₂ v
    hq hv hrelative hs₁ hs₂ hC₁ hC₂
  have hps := hPS q D v hq.function_memLp
    (hq.function_memLp.integrable (by norm_num)) hq.weak_gradient hv
  have hb : ‖D‖ ^ 2 ≤ (C * (‖A₁‖ + ‖A₂‖)) * ‖D‖ ^ 2 + ‖D‖ * ‖R‖ := by
    calc
      ‖D‖ ^ 2 = ⟪D, forcing (domainMeasure U) A₁ A₂ v⟫ + ⟪D, R⟫ := hid
      _ ≤ ‖D‖ * ‖forcing (domainMeasure U) A₁ A₂ v‖ + ‖D‖ * ‖R‖ :=
        add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
      _ ≤ ‖D‖ * ((‖A₁‖ + ‖A₂‖) * ‖v‖) + ‖D‖ * ‖R‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (norm_forcing_le (domainMeasure U) A₁ A₂ v) (norm_nonneg _)) _
      _ ≤ ‖D‖ * ((‖A₁‖ + ‖A₂‖) * (C * ‖D‖)) + ‖D‖ * ‖R‖ := by gcongr
      _ = _ := by ring
  have hden : 0 < 1 - C * (‖A₁‖ + ‖A₂‖) := sub_pos.mpr hsmall
  by_cases hd : ‖D‖ = 0
  · rw [hd]
    exact div_nonneg (norm_nonneg _) hden.le
  have hdpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
  apply (le_div_iff₀ hden).mpr
  by_contra! hfail
  have hm := mul_lt_mul_of_pos_left hfail hdpos
  nlinarith [hb]

/-- Compactness supplies the mean-subtracted L4 field. The only unknown in
the bound is the actual error in the relative weak-gradient equation. -/
theorem norm_gradient_le_residual_of_compact_valued_gauge
    (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (q : Domain → MatrixFiber rank)
    (D R : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (hq : SobolevTest U q D)
    (hrelative : ∀ᵐ x ∂domainMeasure U, ∀ i,
      D x i = q x * A₂ x i - A₁ x i * q x + R x i)
    (hs₁ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₁ x i) = -A₁ x i)
    (hs₂ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₂ x i) = -A₂ x i)
    (hC₁ : WeakNormalCoulomb U A₁) (hC₂ : WeakNormalCoulomb U A₂)
    {C : ℝ} (hPS : CriticalPoincareSobolev (rank := rank) U C)
    (hsmall : C * (‖A₁‖ + ‖A₂‖) < 1)
    {G : Set (MatrixFiber rank)} (hGc : IsCompact G)
    (hG : ∀ᵐ x ∂domainMeasure U, q x ∈ G) :
    ‖D‖ ≤ ‖R‖ / (1 - C * (‖A₁‖ + ‖A₂‖)) := by
  obtain ⟨v, hv⟩ := CompactGroupAlignment.exists_mean_subtracted_L4 U q
    hq.function_memLp.aestronglyMeasurable hGc hG
  exact norm_gradient_le_residual_of_linear_coulomb_tests U q D R A₁ A₂ v
    hq hv hrelative hs₁ hs₂ hC₁ hC₂ hPS hsmall


/-- The compact minimizing-constant theorem for arbitrary nonzero finite
volume. Normalizing the measure reduces it to the proved probability-space
variance theorem, and the positive volume factor is then cancelled. -/
theorem exists_minimizing_constant_finite_measure [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (q : X → MatrixFiber rank) (hq : MemLp q 2 μ)
    {G : Set (MatrixFiber rank)} (hGc : IsCompact G)
    (hG : ∀ᵐ x ∂μ, q x ∈ G) :
    ∃ c ∈ G,
      (∀ b ∈ G, (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤ (∫ x, ‖q x - b‖ ^ 2 ∂μ)) ∧
      (∫ x, ‖q x - c‖ ^ 2 ∂μ) ≤
        2 * (∫ x, ‖q x - (μ.real univ)⁻¹ • (∫ y, q y ∂μ)‖ ^ 2 ∂μ) := by
  letI : NeZero μ := ⟨hμ⟩
  let ν : Measure X := (μ univ)⁻¹ • μ
  have hm0 : μ univ ≠ 0 := NeZero.ne _
  have hmt : μ univ ≠ ∞ := measure_ne_top _ _
  have hinv0 : (μ univ)⁻¹ ≠ 0 := by simp [hmt]
  have hinvt : (μ univ)⁻¹ ≠ ∞ := by simpa using hm0
  have hνq : MemLp q 2 ν := hq.smul_measure hinvt
  have hνG : ∀ᵐ x ∂ν, q x ∈ G := Measure.ae_smul_measure hG _
  have hpos : 0 < ((μ univ)⁻¹).toReal := ENNReal.toReal_pos hinv0 hinvt
  have hm : (∫ y, q y ∂ν) = (μ.real univ)⁻¹ • (∫ y, q y ∂μ) := by
    simp only [ν, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]
  have hscale (c : MatrixFiber rank) :
      (∫ x, ‖q x - c‖ ^ 2 ∂ν) = ((μ univ)⁻¹).toReal * (∫ x, ‖q x - c‖ ^ 2 ∂μ) := by
    simp only [ν, integral_smul_measure, smul_eq_mul]
  obtain ⟨c, hc, hmin, hvar⟩ := MinimizingRotation.exists_minimizing_matrix ν hνq hGc hνG
  refine ⟨c, hc, ?_, ?_⟩
  · intro b hb
    simpa only [hscale, mul_le_mul_iff_right₀ hpos] using hmin b hb
  · rw [hm, hscale, hscale] at hvar
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith [hvar]

/-- The static stability bound also controls the actual L2 distance to a
constant chosen inside the compact target. The ordinary mean L2 Poincare
bound is an explicit domain input, separate from critical L4 Poincare--Sobolev. -/
theorem exists_minimizing_constant_with_residual_bound
    (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (hμ : domainMeasure U ≠ 0) (q : Domain → MatrixFiber rank)
    (D R : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (hq : SobolevTest U q D)
    (hrelative : ∀ᵐ x ∂domainMeasure U, ∀ i,
      D x i = q x * A₂ x i - A₁ x i * q x + R x i)
    (hs₁ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₁ x i) = -A₁ x i)
    (hs₂ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₂ x i) = -A₂ x i)
    (hC₁ : WeakNormalCoulomb U A₁) (hC₂ : WeakNormalCoulomb U A₂)
    {C : ℝ} (hPS : CriticalPoincareSobolev (rank := rank) U C)
    (hsmall : C * (‖A₁‖ + ‖A₂‖) < 1)
    {G : Set (MatrixFiber rank)} (hGc : IsCompact G)
    (hG : ∀ᵐ x ∂domainMeasure U, q x ∈ G)
    {P : ℝ} (hP : 0 ≤ P)
    (hmeanL2 : (∫ x, ‖q x - spatialMean U q‖ ^ 2 ∂domainMeasure U) ≤ P * ‖D‖ ^ 2) :
    ‖D‖ ≤ ‖R‖ / (1 - C * (‖A₁‖ + ‖A₂‖)) ∧
      ∃ c ∈ G,
        (∀ b ∈ G, (∫ x, ‖q x - c‖ ^ 2 ∂domainMeasure U) ≤
          (∫ x, ‖q x - b‖ ^ 2 ∂domainMeasure U)) ∧
        (∫ x, ‖q x - c‖ ^ 2 ∂domainMeasure U) ≤
          2 * P * (‖R‖ / (1 - C * (‖A₁‖ + ‖A₂‖))) ^ 2 := by
  have hd := norm_gradient_le_residual_of_compact_valued_gauge U q D R A₁ A₂
    hq hrelative hs₁ hs₂ hC₁ hC₂ hPS hsmall hGc hG
  obtain ⟨c, hc, hmin, hvar⟩ := exists_minimizing_constant_finite_measure
    (domainMeasure U) hμ q hq.function_memLp hGc hG
  have hs := (sq_le_sq₀ (norm_nonneg D)
    (div_nonneg (norm_nonneg R) (sub_pos.mpr hsmall).le)).mpr hd
  refine ⟨hd, c, hc, hmin, ?_⟩
  change (∫ x, ‖q x - c‖ ^ 2 ∂domainMeasure U) ≤
    2 * (∫ x, ‖q x - spatialMean U q‖ ^ 2 ∂domainMeasure U) at hvar
  calc
    (∫ x, ‖q x - c‖ ^ 2 ∂domainMeasure U) ≤
        2 * (∫ x, ‖q x - spatialMean U q‖ ^ 2 ∂domainMeasure U) := hvar
    _ ≤ 2 * (P * ‖D‖ ^ 2) := mul_le_mul_of_nonneg_left hmeanL2 (by norm_num)
    _ ≤ 2 * P * (‖R‖ / (1 - C * (‖A₁‖ + ‖A₂‖))) ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hP)

end CoulombStability
end
end YangMillsUniqueness.Spatial
