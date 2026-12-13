import YangMillsUniqueness.Spatial.CompactCovariantTwoForm

/-! Quantitative energy of the actual differentiated-cutoff Bianchi
error. A genuine global L2 tensor dchi tensor F is constructed and has
norm bounded by the actual cutoff gradient bound times local curvature.
The cyclic energy estimate retains this error with an explicit constant. -/

namespace YangMillsUniqueness.Spatial.CutoffCovariantCyclicEnergy
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit GlobalH1TwoFormHodge TwoFormHodgeAlgebra
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def cyclic (H : Gradients rank) (i j k : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  derivative H i j k+derivative H j k i+derivative H k i j

theorem cyclic_ae (H : Gradients rank) (i j k : Fin 4) : cyclic H i j k =ᵐ[volume]
    fun x => H i j x k+H j k x i+H k i x j := by
  filter_upwards [Lp.coeFn_add (derivative H i j k+derivative H j k i) (derivative H k i j),
    Lp.coeFn_add (derivative H i j k) (derivative H j k i),projection_ae k (H i j),projection_ae i (H j k),projection_ae j (H k i)]
      with x he ha h₁ h₂ h₃
  change cyclic H i j k x=_ at he
  rw [he]
  change (derivative H i j k+derivative H j k i) x+derivative H k i j x=_
  rw [ha]
  change projection k (H i j) x+projection i (H j k) x+projection j (H k i) x=_
  rw [h₁,h₂,h₃]

variable {U : Set Domain} (hU : MeasurableSet U) {χ : Domain → ℝ}
  (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχU : tsupport χ⊆U) (hχbound : ∀ x∈U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈U,‖WeakCutoff.scalarGradient χ x‖≤L)
  (F : CompactTwoFormHodge.Values rank U)

def error : Gradients rank := CompactTwoFormHodge.gradient hU hχ hχU hχbound hL hdχ F (fun _ _ => 0)

theorem error_ae (i k : Fin 4) : error hU hχ hχU hχbound hL hdχ F i k =ᵐ[volume]
    fun x => WithLp.toLp 2 (fun m : Fin 4 => testDerivative χ x m • F i k x) := by
  have hz := (ae_restrict_iff' hU).mp (Lp.coeFn_zero (CoefficientFiber rank) 2 (domainMeasure U))
  filter_upwards [CompactTwoFormHodge.gradient_ae hU hχ hχU hχbound hL hdχ F (fun _ _ => 0) i k,hz] with x he hz
  change error hU hχ hχU hχbound hL hdχ F i k x=_ at he
  rw [he]
  apply PiLp.ext
  intro m
  change testDerivative χ x m • F i k x+χ x • (0 : Lp (CoefficientFiber rank) 2 (domainMeasure U)) x m=
    testDerivative χ x m • F i k x
  by_cases hx : x∈U
  · have hzv : (0 : Lp (CoefficientFiber rank) 2 (domainMeasure U)) x=(0 : CoefficientFiber rank) := hz hx
    rw [hzv]
    simp only [PiLp.zero_apply,smul_zero,add_zero]
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht)),zero_smul,add_zero]

theorem norm_error_le (i k : Fin 4) : ‖error hU hχ hχU hχbound hL hdχ F i k‖≤L*‖F i k‖ := by
  simpa only [error,norm_zero,add_zero] using CompactCovariantTwoForm.gradient_norm_le hU hχ hχU hχbound hL hdχ F (fun _ _ => 0) i k

include hU hχ hχU hχbound hL hdχ in
theorem cyclicEnergy_le (H : Gradients rank)
    (hC : ∀ i j k,∀ᵐ x ∂volume,H i j x k+H j k x i+H k i x j=
      testDerivative χ x k • F i j x+testDerivative χ x i • F j k x+testDerivative χ x j • F k i x) :
    cyclicEnergy (derivative H)≤9*L^2*(∑ i : Fin 4,∑ k : Fin 4,‖F i k‖^2) := by
  let E := error hU hχ hχU hχbound hL hdχ F
  have he (i j k : Fin 4) : cyclic H i j k=cyclic E i j k := by
    apply Lp.ext
    filter_upwards [cyclic_ae H i j k,cyclic_ae E i j k,error_ae hU hχ hχU hχbound hL hdχ F i j,
      error_ae hU hχ hχU hχbound hL hdχ F j k,error_ae hU hχ hχU hχbound hL hdχ F k i,hC i j k] with x hH hE h₁ h₂ h₃ hc
    change E i j x=_ at h₁
    change E j k x=_ at h₂
    change E k i x=_ at h₃
    rw [hH,hE,h₁,h₂,h₃]
    exact hc
  have henergy : cyclicEnergy (derivative H)=cyclicEnergy (derivative E) := by
    change (∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖cyclic H i j k‖^2)=
      ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖cyclic E i j k‖^2
    simp only [he]
  rw [henergy]
  have hsum : (∑ i : Fin 4,∑ k : Fin 4,‖E i k‖^2)≤L^2*(∑ i : Fin 4,∑ k : Fin 4,‖F i k‖^2) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_error_le hU hχ hχU hχbound hL hdχ F i k) 2).trans_eq (mul_pow _ _ _)
  exact (GlobalCovariantTwoFormFlux.cyclicEnergy_le E).trans (by nlinarith [hsum])

end
end YangMillsUniqueness.Spatial.CutoffCovariantCyclicEnergy
