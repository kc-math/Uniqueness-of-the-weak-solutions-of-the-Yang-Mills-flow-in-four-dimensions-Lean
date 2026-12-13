import YangMillsUniqueness.Spatial.CutoffCovariantCyclicEnergy

/-! Actual compact two-form products commute with subtraction. The
Bianchi cyclic difference is controlled by the SAME cutoff derivative
and native curvature difference, including outside the local domain. -/
namespace YangMillsUniqueness.Spatial.CompactTwoFormDifference
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit GlobalH1TwoFormHodge
open scoped ENNReal Topology BigOperators ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} (hU : MeasurableSet U) {χ : Domain → ℝ}
  (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχU : tsupport χ⊆U) (hχbound : ∀ x∈U,‖χ x‖≤1)
  (F H : CompactTwoFormHodge.Values rank U)

theorem value_sub (i k : Fin 4) :
    CompactTwoFormHodge.value hU hχ hχU hχbound (fun i k => F i k-H i k) i k=
      CompactTwoFormHodge.value hU hχ hχU hχbound F i k-CompactTwoFormHodge.value hU hχ hχU hχbound H i k := by
  have hs := (ae_restrict_iff' hU).mp (Lp.coeFn_sub (F i k) (H i k))
  apply Lp.ext
  filter_upwards [CompactTwoFormHodge.value_ae hU hχ hχU hχbound (fun i k => F i k-H i k) i k,
    CompactTwoFormHodge.value_ae hU hχ hχU hχbound F i k,
    CompactTwoFormHodge.value_ae hU hχ hχU hχbound H i k,
    Lp.coeFn_sub (CompactTwoFormHodge.value hU hχ hχU hχbound F i k)
      (CompactTwoFormHodge.value hU hχ hχU hχbound H i k),hs] with x hd hf hh hc hs
  simp only [Pi.sub_apply] at hc
  rw [hd,hc,hf,hh]
  by_cases hx : x∈U
  · rw [hs hx]
    exact smul_sub _ _ _
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht))]
    simp only [zero_smul,sub_self]

theorem norm_value_difference_le (i k : Fin 4) :
    ‖CompactTwoFormHodge.value hU hχ hχU hχbound F i k-
      CompactTwoFormHodge.value hU hχ hχU hχbound H i k‖≤‖F i k-H i k‖ := by
  rw [←value_sub]
  exact CompactCovariantTwoForm.value_norm_le hU hχ hχU hχbound (fun i k => F i k-H i k) i k

variable {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈U,‖WeakCutoff.scalarGradient χ x‖≤L)
  (C Z : Gradients rank)
  (hC : ∀ i j k,∀ᵐ x ∂volume,C i j x k+C j k x i+C k i x j=
    testDerivative χ x k • F i j x+testDerivative χ x i • F j k x+testDerivative χ x j • F k i x)
  (hZ : ∀ i j k,∀ᵐ x ∂volume,Z i j x k+Z j k x i+Z k i x j=
    testDerivative χ x k • H i j x+testDerivative χ x i • H j k x+testDerivative χ x j • H k i x)

include hU hχU hC hZ in
theorem cyclic_difference_ae (i j k : Fin 4) : ∀ᵐ x ∂volume,
    (C i j-Z i j : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) x k+
      (C j k-Z j k : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) x i+
      (C k i-Z k i : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) x j=
    testDerivative χ x k • (F i j-H i j : Lp (MatrixFiber rank) 2 (domainMeasure U)) x+
      testDerivative χ x i • (F j k-H j k : Lp (MatrixFiber rank) 2 (domainMeasure U)) x+
      testDerivative χ x j • (F k i-H k i : Lp (MatrixFiber rank) 2 (domainMeasure U)) x := by
  have hs (a b : Fin 4) := (ae_restrict_iff' hU).mp (Lp.coeFn_sub (F a b) (H a b))
  filter_upwards [hC i j k,hZ i j k,Lp.coeFn_sub (C i j) (Z i j),Lp.coeFn_sub (C j k) (Z j k),
    Lp.coeFn_sub (C k i) (Z k i),hs i j,hs j k,hs k i] with x hc hz h₁ h₂ h₃ hs₁ hs₂ hs₃
  simp only [Pi.sub_apply] at h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [PiLp.sub_apply]
  calc
    _ = (C i j x k+C j k x i+C k i x j)-(Z i j x k+Z j k x i+Z k i x j) := by abel
    _ = _ := by
      rw [hc,hz]
      by_cases hx : x∈U
      · rw [hs₁ hx,hs₂ hx,hs₃ hx]
        simp only [Pi.sub_apply,smul_sub]
        abel
      · have hn : x∉tsupport χ := fun ht => hx (hχU ht)
        have hd (m : Fin 4) : testDerivative χ x m=0 := by
          unfold testDerivative
          rw [fderiv_of_notMem_tsupport ℝ hn,zero_apply]
        simp only [hd,zero_smul,add_zero,sub_self]

include hU hχ hχU hχbound hL hdχ hC hZ in
theorem cyclicEnergy_difference_le :
    Geometry.TwoFormHodgeAlgebra.cyclicEnergy (derivative (fun i k => C i k-Z i k))≤
      9*L^2*(∑ i : Fin 4,∑ k : Fin 4,‖F i k-H i k‖^2) :=
  CutoffCovariantCyclicEnergy.cyclicEnergy_le hU hχ hχU hχbound hL hdχ (fun i k => F i k-H i k)
    (fun i k => C i k-Z i k) (cyclic_difference_ae hU hχU F H C Z hC hZ)

end
end YangMillsUniqueness.Spatial.CompactTwoFormDifference
