import YangMillsUniqueness.Analysis.HilbertTripleIntervalData

/-! The actual finite-difference energy identity for an interval pivot
primitive and the SAME genuine interval V-valued L2 representative. -/
namespace YangMillsUniqueness.HilbertTripleEnergyDifference
noncomputable section
open MeasureTheory Set Filter TimeTranslationAverage HilbertTripleIntervalData
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def backwardDifference (E : Lp ℝ 2 (volume : Measure ℝ)) (h : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  h⁻¹ • (E-translate E (-h))

theorem backwardDifference_ae (E : Lp ℝ 2 (volume : Measure ℝ)) (h : ℝ) :
    backwardDifference E h =ᵐ[volume] fun t => h⁻¹*(E t-E (t-h)) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (E-translate E (-h)),Lp.coeFn_sub E (translate E (-h)),
    translate_ae E (-h)] with t hs hd ht
  change backwardDifference E h t=_ at hs
  rw [hs]
  change h⁻¹*((E-translate E (-h)) t)=_
  rw [hd]
  change h⁻¹*(E t-translate E (-h) t)=_
  rw [ht]
  have he : -h+t=t-h := by ring
  rw [he]

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : ℝ} (i : V →L[ℝ] H) (u : ℝ → H) (hu : ContinuousOn u (Icc 0 T))
variable (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
  (hq : (fun t => i (q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u)
  (hp : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)=
    ∫ s in 0..t,f s)
local notation "Q" => extend q
local notation "E" => energyClass u hu
local notation "P" => primitivePath i u f

include hq hp in
theorem same_representatives : ∀ᵐ t ∂volume,t∈Icc 0 T →
    E t=‖i (Q t)‖^2 ∧ P t=HilbertTripleDuality.pivot i (i (Q t)) := by
  have hqr : ∀ᵐ t ∂volume,t∈Icc 0 T → i (q t)=u t :=
    (ae_restrict_iff' measurableSet_Icc).mp hq
  have hQ : ∀ᵐ t ∂volume,t∈Icc 0 T → Q t=q t := extend_ae_inside q
  have hE : ∀ᵐ t ∂volume,t∈Icc 0 T → E t=‖u t‖^2 := energyClass_ae_inside u hu
  filter_upwards [hqr,hQ,hE] with t hqt hQt hEt ht
  have hval : i (Q t)=u t := (congrArg i (hQt ht)).trans (hqt ht)
  refine ⟨?_,?_⟩
  · exact (hEt ht).trans (congrArg (fun x : H => ‖x‖^2) hval.symm)
  · exact (primitivePath_eq i u f hp ht).trans
      (congrArg (HilbertTripleDuality.pivot i) hval.symm)

omit [InnerProductSpace ℝ H] in
theorem testOperator_sum_ae {η : ℝ → ℝ} (hη : Model.IsTimeTest T η)
    (z : Lp V 2 (volume : Measure ℝ)) (h : ℝ) :
    testOperator hη (z+translate z (-h)) =ᵐ[volume] fun t => η t • (z t+z (t-h)) := by
  filter_upwards [testOperator_ae hη (z+translate z (-h)),
    Lp.coeFn_add z (translate z (-h)),translate_ae z (-h)] with t ht ha hz
  rw [ht,ha]
  change η t • (z t+translate z (-h) t)=_
  rw [hz]
  have he : -h+t=t-h := by ring
  rw [he]

include hq hp in
theorem finite_difference {η : ℝ → ℝ} (hη : Model.IsTimeTest T η)
    {δ h : ℝ} (hmargin : ∀ t,η t≠0 → ∀ k,0<k → k<δ → t∈Icc 0 T ∧ t-k∈Icc 0 T)
    (hh : 0<h) (hδ : h<δ) :
    TimeTranslationPairing.pairing (TimeTestDifference.testClass hη) (backwardDifference E h)=
      HilbertTripleDuality.timePairing (average (extend f) h)
        (testOperator hη (Q+translate Q (-h))) := by
  rw [TimeTranslationPairing.pairing_eq_integral,HilbertTripleDuality.timePairing_eq_integral]
  have hg := same_representatives i u hu q f hq hp
  have hgshift := (measurePreserving_add_left volume (-h)).quasiMeasurePreserving.ae hg
  apply integral_congr_ae
  filter_upwards [TimeTestDifference.testClass_ae hη,backwardDifference_ae E h,
    testOperator_sum_ae hη Q h,average_ae_difference i u f hh,hg,hgshift] with t hηt hd ht ha hgood hprev
  have he : -h+t=t-h := by ring
  rw [he] at hprev
  rw [hηt,hd,ht]
  by_cases hz : η t=0
  · rw [hz,zero_mul,zero_smul,map_zero]
  · obtain ⟨htI,hthI⟩ := hmargin t hz h hh hδ
    obtain ⟨hE,hP⟩ := hgood htI
    obtain ⟨hEb,hPb⟩ := hprev hthI
    rw [ha,hP,hPb,hE,hEb,HilbertTripleDuality.energy_increment i (Q t) (Q (t-h))]
    simp only [smul_apply,map_smul,smul_eq_mul]

end
end YangMillsUniqueness.HilbertTripleEnergyDifference
