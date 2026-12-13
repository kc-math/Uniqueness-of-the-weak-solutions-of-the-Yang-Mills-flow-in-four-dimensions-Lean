import YangMillsUniqueness.Spatial.NormalBallDensity
import YangMillsUniqueness.Geometry.NormalBallHodge
import YangMillsUniqueness.Geometry.WeakNormalBallCharacterization

/-!
# Normal div-curl estimates for actual weak Sobolev one-forms

Normal-preserving smooth approximation passes the proved smooth Gaffney
estimate to the full weak graph. Every derivative, curl and divergence
below is an actual L2 class; the estimate is not an analytic premise.
-/

namespace YangMillsUniqueness.Geometry.WeakNormalBallHodge

noncomputable section
open MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment BallPoincare WeakBallTrace NormalBallDensity WeakBallTraceSums
open WeakNormalBallTrace CoordinateCurvature
open scoped Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def gradientEnergy {c : Domain} {r : ℝ} (D : Gradients (rank := rank) c r) : ℝ := ∑ i, ‖D i‖ ^ 2

def curlCoefficient {c : Domain} {r : ℝ} (D : Gradients (rank := rank) c r) (i j : Fin 4) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  WeakSobolevClosed.coefficientProjection (ball c r) i (D j) -
    WeakSobolevClosed.coefficientProjection (ball c r) j (D i)

def curlEnergy {c : Domain} {r : ℝ} (D : Gradients (rank := rank) c r) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, ‖curlCoefficient D i j‖ ^ 2

private theorem norm_sq_eq_integral_of_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Domain} (q : Lp V 2 μ) {f : Domain → V} (hf : q =ᵐ[μ] f) :
    ‖q‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]

private theorem integrable_norm_sq_of_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Domain} (q : Lp V 2 μ) {f : Domain → V} (hf : q =ᵐ[μ] f) :
    Integrable (fun x => ‖f x‖ ^ 2) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) q q).congr
  filter_upwards [hf] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]

theorem gradientEnergy_eq_integral (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (D : Gradients (rank := rank) c r)
    (hD : ∀ i, D i =ᵐ[domainMeasure (ball c r)] coordinateGradient (fun x => A x i)) :
    gradientEnergy D = ∫ x in ball c r, CompactSupportHodge.gradientNormSq A x := by
  have he (i : Fin 4) := norm_sq_eq_integral_of_ae (D i) (hD i)
  have hi (i : Fin 4) := integrable_norm_sq_of_ae (D i) (hD i)
  simp only [gradientEnergy, he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [coordinateGradient, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply,
      CompactSupportHodge.gradientNormSq, derivativeArray]
    exact Finset.sum_comm

theorem curlCoefficient_ae (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (D : Gradients (rank := rank) c r)
    (hD : ∀ i, D i =ᵐ[domainMeasure (ball c r)] coordinateGradient (fun x => A x i)) (i j : Fin 4) :
    curlCoefficient D i j =ᵐ[domainMeasure (ball c r)] fun x => CompactSupportHodge.exteriorDerivative A x i j := by
  filter_upwards [Lp.coeFn_sub (WeakSobolevClosed.coefficientProjection (ball c r) i (D j))
    (WeakSobolevClosed.coefficientProjection (ball c r) j (D i)),
    WeakSobolevClosed.coefficientProjection_ae (ball c r) i (D j),
    WeakSobolevClosed.coefficientProjection_ae (ball c r) j (D i), hD i, hD j]
    with x hx hi hj hDi hDj
  change ((WeakSobolevClosed.coefficientProjection (ball c r) i (D j) -
    WeakSobolevClosed.coefficientProjection (ball c r) j (D i)) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) x = _
  rw [hx]
  change WeakSobolevClosed.coefficientProjection (ball c r) i (D j) x -
    WeakSobolevClosed.coefficientProjection (ball c r) j (D i) x = _
  rw [hi, hj, hDi, hDj]
  rfl

theorem curlEnergy_eq_integral (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (D : Gradients (rank := rank) c r)
    (hD : ∀ i, D i =ᵐ[domainMeasure (ball c r)] coordinateGradient (fun x => A x i)) :
    curlEnergy D = ∫ x in ball c r, twoFormNormSq (CompactSupportHodge.exteriorDerivative A x) := by
  have hi (i j : Fin 4) := integrable_norm_sq_of_ae (curlCoefficient D i j) (curlCoefficient_ae c r A D hD i j)
  have he (i j : Fin 4) := norm_sq_eq_integral_of_ae (curlCoefficient D i j) (curlCoefficient_ae c r A D hD i j)
  simp only [twoFormNormSq]
  rw [integral_const_mul]
  change curlEnergy D = (1 / 2) * ∫ x, (∑ i, ∑ j, ‖CompactSupportHodge.exteriorDerivative A x i j‖ ^ 2)
    ∂domainMeasure (ball c r)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), ← he]
  rfl

theorem weakDivergence_ae (c : Domain) (r : ℝ) (A : MatrixConnection rank)
    (D : Gradients (rank := rank) c r)
    (hD : ∀ i, D i =ᵐ[domainMeasure (ball c r)] coordinateGradient (fun x => A x i)) :
    weakDivergence D =ᵐ[domainMeasure (ball c r)] CompactSupportHodge.divergence A := by
  have he (i : Fin 4) : WeakSobolevClosed.coefficientProjection (ball c r) i (D i) =ᵐ[domainMeasure (ball c r)]
      fun x => derivativeArray A x i i := by
    filter_upwards [WeakSobolevClosed.coefficientProjection_ae (ball c r) i (D i), hD i] with x hx hy
    rw [hx, hy]
    rfl
  filter_upwards [lp_sum_ae Finset.univ (fun i => WeakSobolevClosed.coefficientProjection (ball c r) i (D i)),
    ae_all_iff.mpr he] with x hx hall
  change ((∑ i, WeakSobolevClosed.coefficientProjection (ball c r) i (D i)) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) x = _
  rw [hx]
  exact Finset.sum_congr rfl fun i _ => hall i

/-- The smooth div-curl theorem expressed through actual matching L2
gradient classes, with no integral/norm identification supplied. -/
theorem smooth_energy_le (c : Domain) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 2 (fun x => A x i))
    (hν : ∀ x ∈ sphere c r, NormalBallCurrent.normalContraction c A x = 0)
    (D : Gradients (rank := rank) c r)
    (hD : ∀ i, D i =ᵐ[domainMeasure (ball c r)] coordinateGradient (fun x => A x i)) :
    gradientEnergy D ≤ curlEnergy D + ‖weakDivergence D‖ ^ 2 := by
  rw [gradientEnergy_eq_integral c r A D hD, curlEnergy_eq_integral c r A D hD,
    norm_sq_eq_integral_of_ae (weakDivergence D) (weakDivergence_ae c r A D hD)]
  exact NormalBallHodge.integral_gradientNormSq_le c hr A hA hν

/-- The actual weak Euclidean Gaffney estimate with normal boundary
trace zero. The sharp smooth energy constant one survives the limit. -/
theorem gradientEnergy_le_curl_add_divergence (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (hν : normalTrace c hr q D hw = 0) :
    gradientEnergy D ≤ curlEnergy D + ‖weakDivergence D‖ ^ 2 := by
  obtain ⟨A⟩ := nonempty_normalApproximation c hr q D hw hν
  let Dn := fun n i => (A.coefficients i).gradient n
  have hgrad : Tendsto (fun n => gradientEnergy (Dn n)) atTop (𝓝 (gradientEnergy D)) :=
    tendsto_finsetSum Finset.univ fun i _ => ((A.coefficients i).gradient_tendsto.norm.pow 2)
  have hcurl (i j : Fin 4) : Tendsto (fun n => curlCoefficient (Dn n) i j) atTop (𝓝 (curlCoefficient D i j)) :=
    ((WeakSobolevClosed.coefficientProjection (ball c r) i).continuous.tendsto _ |>.comp
      (A.coefficients j).gradient_tendsto).sub
    ((WeakSobolevClosed.coefficientProjection (ball c r) j).continuous.tendsto _ |>.comp
      (A.coefficients i).gradient_tendsto)
  have hcurlE : Tendsto (fun n => curlEnergy (Dn n)) atTop (𝓝 (curlEnergy D)) :=
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      (hcurl i j).norm.pow 2).const_mul (1 / 2)
  have hdiv : Tendsto (fun n => weakDivergence (Dn n)) atTop (𝓝 (weakDivergence D)) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      (WeakSobolevClosed.coefficientProjection (ball c r) i).continuous.tendsto _ |>.comp
        (A.coefficients i).gradient_tendsto
  apply le_of_tendsto_of_tendsto hgrad (hcurlE.add (hdiv.norm.pow 2))
  exact Eventually.of_forall fun n => smooth_energy_le c hr
    (fun x i => (A.coefficients i).field n x) (fun i => ((A.coefficients i).smooth n).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (A.normal n) (Dn n) (fun i => (A.coefficients i).gradient_ae n)

/-- For weak normal Coulomb fields, ordinary curl alone controls the
full weak gradient energy. -/
theorem gradientEnergy_le_curl_of_weakNormalCoulomb (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) : gradientEnergy D ≤ curlEnergy D := by
  obtain ⟨hd, hν⟩ := (WeakNormalBallCharacterization.weakNormalCoulomb_iff c hr q D hw).mp hC
  simpa only [hd, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
    gradientEnergy_le_curl_add_divergence c hr q D hw hν

/-- Scaled L2 control of the entire weak normal Coulomb one-form by curl. -/
theorem valueEnergy_le_curl_of_weakNormalCoulomb (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q)) :
    (∑ i, ‖q i‖ ^ 2) ≤ 64 * r ^ 2 * curlEnergy D := by
  have hp (i : Fin 4) : ‖q i‖ ^ 2 ≤ 64 * r ^ 2 * ‖D i‖ ^ 2 := by
    calc
      _ ≤ (8 * r * ‖D i‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
          (WeakNormalBallCharacterization.coefficient_norm_le c hr q D hw hC i)
      _ = _ := by ring
  calc
    _ ≤ 64 * r ^ 2 * gradientEnergy D := by
      rw [gradientEnergy, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hp i
    _ ≤ _ := mul_le_mul_of_nonneg_left (gradientEnergy_le_curl_of_weakNormalCoulomb c hr q D hw hC) (by positivity)

private theorem eq_zero_of_sum_norm_sq_nonpos {V : Type*} [NormedAddCommGroup V]
    (a : Fin 4 → V) (hs : (∑ j, ‖a j‖ ^ 2) ≤ 0) (i : Fin 4) : a i = 0 := by
  have hi : ‖a i‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans hs) (sq_nonneg _)))

/-- There is no weak harmonic one-form kernel with the normal boundary
condition on a Euclidean four-ball. This uses the proved estimates rather
than a topological or regularity assumption. -/
theorem eq_zero_of_curl_eq_zero (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hC : WeakNormalCoulomb (ball c r) (coefficientField q))
    (hcurl : ∀ i j, curlCoefficient D i j = 0) : (∀ i, q i = 0) ∧ (∀ i, D i = 0) := by
  have he : curlEnergy D = 0 := by
    simp only [curlEnergy, hcurl, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
  have hgrad := gradientEnergy_le_curl_of_weakNormalCoulomb c hr q D hw hC
  have hvalue := valueEnergy_le_curl_of_weakNormalCoulomb c hr q D hw hC
  rw [he] at hgrad
  rw [he, mul_zero] at hvalue
  exact ⟨eq_zero_of_sum_norm_sq_nonpos q hvalue, eq_zero_of_sum_norm_sq_nonpos D hgrad⟩

end
end YangMillsUniqueness.Geometry.WeakNormalBallHodge
