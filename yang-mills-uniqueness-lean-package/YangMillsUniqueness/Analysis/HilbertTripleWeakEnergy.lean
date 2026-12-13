import YangMillsUniqueness.Analysis.HilbertTripleEnergyDifference

/-! Strong L2 differences yield the actual scalar distributional energy
identity for the SAME interval V-valued representative and dual rate. -/
namespace YangMillsUniqueness.HilbertTripleWeakEnergy
noncomputable section
open MeasureTheory Set Filter TimeTranslationAverage HilbertTripleIntervalData
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

omit [InnerProductSpace ℝ H] in
theorem energy_derivative_pairing (u : ℝ → H) (hu : ContinuousOn u (Icc 0 T))
    {η : ℝ → ℝ} (hη : Model.IsTimeTest T η) :
    TimeTranslationPairing.pairing (energyClass u hu) (TimeTestDifference.derivativeClass hη)=
      ∫ t in Icc 0 T,‖u t‖^2*deriv η t := by
  rw [TimeTranslationPairing.pairing_eq_integral,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [energyClass_ae u hu,TimeTestDifference.derivativeClass_ae hη] with t he hd
  rw [he,hd]
  by_cases ht : t∈Icc 0 T
  · rw [indicator_of_mem ht _,indicator_of_mem ht _]
  · rw [indicator_of_notMem ht _,indicator_of_notMem ht _,zero_mul]

theorem rate_test_pairing
    (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
    {η : ℝ → ℝ} (hη : Model.IsTimeTest T η) :
    HilbertTripleDuality.timePairing (extend f) (testOperator hη (extend q))=
      ∫ t in Icc 0 T,η t*f t (q t) := by
  rw [HilbertTripleDuality.timePairing_eq_integral,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [testOperator_ae hη (extend q),
    L2ZeroExtension.extend_ae volume (Icc 0 T) measurableSet_Icc f,
    L2ZeroExtension.extend_ae volume (Icc 0 T) measurableSet_Icc q] with t ho hf hq
  change extend f t=_ at hf
  change extend q t=_ at hq
  rw [ho,hf,hq]
  by_cases ht : t∈Icc 0 T
  · rw [indicator_of_mem ht _,indicator_of_mem ht _,indicator_of_mem ht _,map_smul]
    rfl
  · simp only [indicator_of_notMem ht,smul_zero,map_zero]

theorem integrable_rate
    (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    IntegrableOn (fun t => f t (q t)) (Icc 0 T) :=
  memLp_one_iff_integrable.mp
    ((HilbertTripleDuality.evaluation (V := V)).memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp q))

theorem weak_energy (i : V →L[ℝ] H) (u : ℝ → H) (hu : ContinuousOn u (Icc 0 T))
    (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hq : (fun t => i (q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u)
    (hp : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)=
      ∫ s in 0..t,f s)
    {η : ℝ → ℝ} (hη : Model.IsTimeTest T η) :
    (∫ t in Icc 0 T,‖u t‖^2*deriv η t) = -(2*∫ t in Icc 0 T,η t*f t (q t)) := by
  obtain ⟨δ,hδ,hm⟩ := exists_backward_margin hη
  have hevent : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      -(TimeTranslationPairing.pairing (energyClass u hu) (TimeTestDifference.forward hη h))=
        HilbertTripleDuality.timePairing (average (extend f) h)
          (testOperator hη (extend q+translate (extend q) (-h))) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with h hh hl
    have he := HilbertTripleEnergyDifference.finite_difference i u hu q f hq hp hη hm hh hl
    rw [HilbertTripleEnergyDifference.backwardDifference,TimeTranslationPairing.difference_duality,
      ← TimeTestDifference.forward_eq_difference hη hh] at he
    exact he
  have hleft := (((TimeTranslationPairing.pairing (energyClass u hu)).continuous.tendsto
    (TimeTestDifference.derivativeClass hη)).comp (TimeTestDifference.tendsto_forward hη)).neg
  have hright := HilbertTripleDuality.tendsto_average_pairing_sum (extend f) (extend q) (testOperator hη)
  have he := tendsto_nhds_unique_of_eventuallyEq hleft hright hevent
  rw [energy_derivative_pairing u hu hη,rate_test_pairing q f hη] at he
  linarith

end
end YangMillsUniqueness.HilbertTripleWeakEnergy
