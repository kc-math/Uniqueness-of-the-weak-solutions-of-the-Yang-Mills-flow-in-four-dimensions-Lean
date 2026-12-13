import YangMillsUniqueness.Spatial.CompactTwoFormHodge
import YangMillsUniqueness.Spatial.GlobalCovariantTwoFormFlux
import YangMillsUniqueness.Analysis.LpZeroExtension

/-! Genuine compact localization of a covariant weak two-form. The
connection is extended only as an L4 field, with its exact norm. The
global cutoff covariant gradient is constructed from the actual global
weak gradient and critical Sobolev field. Its product rule retains dchi. -/

namespace YangMillsUniqueness.Spatial.CompactCovariantTwoForm
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open CompactTwoFormHodge
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} (hU : MeasurableSet U)

def connection (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) :
    Lp (CoefficientFiber rank) 4 (volume : Measure Domain) := LpZeroExtension.extend volume U hU 4 a

theorem norm_connection (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) : ‖connection hU a‖=‖a‖ :=
  LpZeroExtension.norm_extend volume U hU 4 a

theorem connection_ae (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) :
    connection hU a =ᵐ[volume] U.indicator a := LpZeroExtension.extend_ae volume U hU 4 a

variable [IsFiniteMeasure (domainMeasure U)] {χ : Domain → ℝ}
  (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ) (hχU : tsupport χ⊆U)
  (hχbound : ∀ x∈U,‖χ x‖≤1) {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈U,‖WeakCutoff.scalarGradient χ x‖≤L)
  (F : Values rank U) (D : Gradients rank U) (hw : ∀ i k,WeakGradient U (F i k) (D i k))

def covariant (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) : GlobalH1TwoFormHodge.Gradients rank :=
  GlobalCovariantTwoFormFlux.covariant (value hU hχ hχU hχbound F) (gradient hU hχ hχU hχbound hL hdχ F D)
    (weak hU hχ hχU hχbound hL hdχ hsχ F D hw) (connection hU a)

theorem hasCovariantGradient (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (i k : Fin 4) :
    Gauge.WeakCovariantGauge.HasCovariantGradient univ (connection hU a) (value hU hχ hχU hχbound F i k)
      (covariant hU hχ hsχ hχU hχbound hL hdχ F D hw a i k) :=
  GlobalCovariantTwoFormFlux.has_covariantGradient _ _ _ _ i k

omit [IsFiniteMeasure (domainMeasure U)] in
theorem value_norm_le (i k : Fin 4) : ‖value hU hχ hχU hχbound F i k‖≤‖F i k‖ := by
  simpa only [value,Lp.toLp_coeFn] using WeakCutoff.norm_cutoffValueLp_le hU hχ.continuous hχU (Lp.memLp (F i k)) hχbound

omit [IsFiniteMeasure (domainMeasure U)] in
theorem gradient_norm_le (i k : Fin 4) : ‖gradient hU hχ hχU hχbound hL hdχ F D i k‖≤L*‖F i k‖+‖D i k‖ := by
  simpa only [gradient,Lp.toLp_coeFn] using WeakCutoff.norm_cutoffGradientLp_le hU (hχ.of_le (by simp)) hχU
    (Lp.memLp (F i k)) (Lp.memLp (D i k)) hχbound hL hdχ

theorem covariant_ae (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (C : Gradients rank U)
    (hC : ∀ i k,C i k =ᵐ[domainMeasure U] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (i k : Fin 4) : covariant hU hχ hsχ hχU hχbound hL hdχ F D hw a i k =ᵐ[volume]
      fun x => WithLp.toLp 2 (fun m : Fin 4 => testDerivative χ x m • F i k x+χ x • C i k x m) := by
  have hc := (ae_restrict_iff' hU).mp (hC i k)
  filter_upwards [GlobalCovariantTwoFormFlux.covariant_ae (value hU hχ hχU hχbound F)
      (gradient hU hχ hχU hχbound hL hdχ F D) (weak hU hχ hχU hχbound hL hdχ hsχ F D hw) (connection hU a) i k,
    value_ae hU hχ hχU hχbound F i k,gradient_ae hU hχ hχU hχbound hL hdχ F D i k,
    connection_ae hU a,hc] with x he hv hg ha hc
  change covariant hU hχ hsχ hχU hχbound hL hdχ F D hw a i k x=_ at he
  rw [he,hg,hv,ha]
  apply PiLp.ext
  intro m
  by_cases hx : x∈U
  · rw [indicator_of_mem hx a]
    have hcm := congrArg (fun z : CoefficientFiber rank => z m) (hc hx)
    change C i k x m=D i k x m+⁅a x m,F i k x⁆ at hcm
    change testDerivative χ x m • F i k x+χ x • D i k x m+⁅a x m,χ x • F i k x⁆=
      testDerivative χ x m • F i k x+χ x • C i k x m
    rw [hcm,smul_add]
    simp only [Ring.lie_def,Reuse.mul_real_smul,Reuse.real_smul_mul,smul_sub]
    abel
  · have hn : x∉tsupport χ := fun ht => hx (hχU ht)
    have hz : χ x=0 := image_eq_zero_of_notMem_tsupport hn
    have hd : testDerivative χ x m=0 := by
      unfold testDerivative
      rw [fderiv_of_notMem_tsupport ℝ hn,zero_apply]
    rw [indicator_of_notMem hx a]
    change testDerivative χ x m • F i k x+χ x • D i k x m+⁅(0 : CoefficientFiber rank) m,χ x • F i k x⁆=
      testDerivative χ x m • F i k x+χ x • C i k x m
    simp only [hz,hd,zero_smul,PiLp.zero_apply,Ring.lie_def,zero_mul,mul_zero,sub_self,add_zero]

theorem covariant_support (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (C : Gradients rank U)
    (hC : ∀ i k,C i k =ᵐ[domainMeasure U] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (i k : Fin 4) : ∀ᵐ x ∂volume,x∉tsupport χ → covariant hU hχ hsχ hχU hχbound hL hdχ F D hw a i k x=0 := by
  filter_upwards [covariant_ae hU hχ hsχ hχU hχbound hL hdχ F D hw a C hC i k] with x he
  intro hx
  rw [he]
  apply PiLp.ext
  intro m
  have hd : testDerivative χ x m=0 := by
    unfold testDerivative
    rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]
  simp only [PiLp.toLp_apply,image_eq_zero_of_notMem_tsupport hx,hd,zero_smul,add_zero,PiLp.zero_apply]

theorem cyclic_ae (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (C : Gradients rank U)
    (hC : ∀ i k,C i k =ᵐ[domainMeasure U] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (i j k : Fin 4) : ∀ᵐ x ∂volume,
    covariant hU hχ hsχ hχU hχbound hL hdχ F D hw a i j x k+
      covariant hU hχ hsχ hχU hχbound hL hdχ F D hw a j k x i+
      covariant hU hχ hsχ hχU hχbound hL hdχ F D hw a k i x j=
    χ x • (C i j x k+C j k x i+C k i x j)+
      (testDerivative χ x k • F i j x+testDerivative χ x i • F j k x+testDerivative χ x j • F k i x) := by
  filter_upwards [covariant_ae hU hχ hsχ hχU hχbound hL hdχ F D hw a C hC i j,
    covariant_ae hU hχ hsχ hχU hχbound hL hdχ F D hw a C hC j k,
    covariant_ae hU hχ hsχ hχU hχbound hL hdχ F D hw a C hC k i] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [PiLp.toLp_apply,smul_add]
  abel

end
end YangMillsUniqueness.Spatial.CompactCovariantTwoForm
