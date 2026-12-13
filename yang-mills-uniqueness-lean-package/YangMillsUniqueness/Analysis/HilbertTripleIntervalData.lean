import YangMillsUniqueness.Analysis.HilbertTripleDuality
import YangMillsUniqueness.Analysis.TimeTestDifference
import YangMillsUniqueness.Analysis.TimeTranslationPairing
import YangMillsUniqueness.Analysis.L2ZeroExtension

/-! Genuine interval L2 classes, their zero extensions, and the actual
pivot-valued primitive used in the Hilbert-triple energy argument. -/
namespace YangMillsUniqueness.HilbertTripleIntervalData
noncomputable section
open MeasureTheory Set Filter TimeTranslationAverage
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : ℝ}
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def extend {E : Type*} [NormedAddCommGroup E] (q : Lp E 2 ν) : Lp E 2 (volume : Measure ℝ) :=
  L2ZeroExtension.extend volume (Icc 0 T) measurableSet_Icc q

theorem extend_ae_inside {E : Type*} [NormedAddCommGroup E] (q : Lp E 2 ν) :
    ∀ᵐ t ∂volume,t∈Icc 0 T → extend q t=q t :=
  (ae_restrict_iff' measurableSet_Icc).mp
    (L2ZeroExtension.extend_ae_restrict volume (Icc 0 T) measurableSet_Icc q)

theorem extend_ae_of_ae {E : Type*} [NormedAddCommGroup E] (q : Lp E 2 ν)
    {g : ℝ → E} (hg : q =ᵐ[ν] g) : extend q =ᵐ[volume] (Icc 0 T).indicator g := by
  have he := (ae_restrict_iff' measurableSet_Icc).mp hg
  filter_upwards [L2ZeroExtension.extend_ae volume (Icc 0 T) measurableSet_Icc q,he] with t ht htg
  change extend q t=_ at ht
  rw [ht]
  by_cases hmem : t∈Icc 0 T
  · rw [indicator_of_mem hmem _,indicator_of_mem hmem _,htg hmem]
  · rw [indicator_of_notMem hmem _,indicator_of_notMem hmem _]

theorem extend_integral (f : Lp (StrongDual ℝ V) 2 ν) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ s in 0..t,extend f s)=∫ s in 0..t,f s := by
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  exact L2ZeroExtension.integral_subset volume (Icc 0 T) measurableSet_Icc f measurableSet_Ioc
    (fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩)

omit [InnerProductSpace ℝ H] in
theorem energy_memLp (u : ℝ → H) (hu : ContinuousOn u (Icc 0 T)) :
    MemLp (fun t => ‖u t‖^2) 2 ν := by
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hc : ContinuousOn (fun t => ‖u t‖^2) (Icc 0 T) := hu.norm.pow 2
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  exact hC t ht

omit [InnerProductSpace ℝ H] in
def energyClass (u : ℝ → H) (hu : ContinuousOn u (Icc 0 T)) : Lp ℝ 2 (volume : Measure ℝ) :=
  extend ((energy_memLp u hu).toLp (fun t => ‖u t‖^2))

omit [InnerProductSpace ℝ H] in
theorem energyClass_ae (u : ℝ → H) (hu : ContinuousOn u (Icc 0 T)) :
    energyClass u hu =ᵐ[volume] (Icc 0 T).indicator (fun t => ‖u t‖^2) :=
  extend_ae_of_ae _ (MemLp.coeFn_toLp _)

omit [InnerProductSpace ℝ H] in
theorem energyClass_ae_inside (u : ℝ → H) (hu : ContinuousOn u (Icc 0 T)) :
    ∀ᵐ t ∂volume,t∈Icc 0 T → energyClass u hu t=‖u t‖^2 :=
  (energyClass_ae u hu).mono fun _ ht hmem => ht.trans (indicator_of_mem hmem _)

def primitivePath (i : V →L[ℝ] H) (u : ℝ → H) (f : Lp (StrongDual ℝ V) 2 ν)
    (t : ℝ) : StrongDual ℝ V := HilbertTripleDuality.pivot i (u 0)+∫ s in 0..t,extend f s

theorem primitivePath_primitive (i : V →L[ℝ] H) (u : ℝ → H) (f : Lp (StrongDual ℝ V) 2 ν)
    (t : ℝ) : primitivePath i u f t-HilbertTripleDuality.pivot i (u 0)=∫ s in 0..t,extend f s := by
  simp only [primitivePath,add_sub_cancel_left]

theorem primitivePath_eq (i : V →L[ℝ] H) (u : ℝ → H) (f : Lp (StrongDual ℝ V) 2 ν)
    (hp : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)=
      ∫ s in 0..t,f s) {t : ℝ} (ht : t∈Icc 0 T) :
    primitivePath i u f t=HilbertTripleDuality.pivot i (u t) := by
  rw [primitivePath,extend_integral f ht,← hp t ht]
  abel

theorem average_ae_difference (i : V →L[ℝ] H) (u : ℝ → H) (f : Lp (StrongDual ℝ V) 2 ν)
    {h : ℝ} (hh : 0<h) :
    average (extend f) h =ᵐ[volume] fun t => h⁻¹ •
      (primitivePath i u f t-primitivePath i u f (t-h)) :=
  TimeDifferenceQuotient.average_ae_difference _ (primitivePath_primitive i u f) hh

theorem exists_test_bound {η : ℝ → ℝ} (hη : Model.IsTimeTest T η) :
    ∃ C : ℝ, 0≤C ∧ ∀ t,‖η t‖≤C := by
  obtain ⟨C,hC⟩ := hη.2.1.isCompact.exists_bound_of_continuousOn hη.1.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun t => ?_⟩
  by_cases ht : t∈tsupport η
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport ht,norm_zero]
    exact le_max_right _ _

def testData {η : ℝ → ℝ} (hη : Model.IsTimeTest T η) : Spatial.BoundedScalarLpOperator.Data
    (volume : Measure ℝ) where
  value := η
  measurable := hη.1.continuous.aestronglyMeasurable
  bound := Classical.choose (exists_test_bound hη)
  nonneg := (Classical.choose_spec (exists_test_bound hη)).1
  bounded := Eventually.of_forall (Classical.choose_spec (exists_test_bound hη)).2

def testOperator {η : ℝ → ℝ} (hη : Model.IsTimeTest T η) :
    Lp V 2 (volume : Measure ℝ) →L[ℝ] Lp V 2 (volume : Measure ℝ) :=
  Spatial.BoundedScalarLpOperator.operator (testData hη) 2

theorem testOperator_ae {η : ℝ → ℝ} (hη : Model.IsTimeTest T η)
    (q : Lp V 2 (volume : Measure ℝ)) : testOperator hη q =ᵐ[volume] fun t => η t • q t :=
  Spatial.BoundedScalarLpOperator.operator_ae (testData hη) 2 q

theorem exists_backward_margin {η : ℝ → ℝ} (hη : Model.IsTimeTest T η) :
    ∃ δ>0,∀ t,η t≠0 → ∀ h,0<h → h<δ → t∈Icc 0 T ∧ t-h∈Icc 0 T := by
  by_cases hK : (tsupport η).Nonempty
  · obtain ⟨l,hl,hmin⟩ := hη.2.1.isCompact.exists_isMinOn hK
      (continuousOn_id : ContinuousOn (fun t : ℝ => t) (tsupport η))
    refine ⟨l,(hη.2.2 hl).1,fun t ht h hh hhl => ?_⟩
    have hts : t∈tsupport η := subset_tsupport η ht
    have hlt : l≤t := hmin hts
    have htT : t<T := (hη.2.2 hts).2
    constructor <;> constructor <;> linarith [(hη.2.2 hts).1]
  · refine ⟨1,by norm_num,fun t ht => ?_⟩
    exact False.elim (hK ⟨t,subset_tsupport η ht⟩)

end
end YangMillsUniqueness.HilbertTripleIntervalData
