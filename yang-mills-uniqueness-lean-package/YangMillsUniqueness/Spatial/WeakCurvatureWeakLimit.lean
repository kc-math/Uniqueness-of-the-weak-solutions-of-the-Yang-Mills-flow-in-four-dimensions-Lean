import YangMillsUniqueness.Spatial.WeakCurvatureLimit
import YangMillsUniqueness.Analysis.WeakTimeDerivative

/-! Strong L2 connection convergence and genuine weak L2 curvature
convergence preserve the actual compact-test curvature equation.
No full derivative, source, Model continuity or energy contract is used. -/
namespace YangMillsUniqueness.Spatial.WeakCurvatureWeakLimit
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment WeakExterior
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

private theorem test_equation {V : Type*} [AddCommGroup V] (J K L B : V) :
    J-K=-(L-B) ↔ L=-(J-K)+B := by
  constructor
  · intro h
    exact sub_eq_iff_eq_add.mp (neg_eq_iff_eq_neg.mp h.symm)
  · intro h
    have he := congrArg Neg.neg (sub_eq_iff_eq_add.mpr h)
    simpa only [neg_neg] using he.symm

private def test {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain→ℝ) (hf : MemLp f ∞ (domainMeasure U))
    (P : V→L[ℝ] MatrixFiber rank) : Lp V 1 (domainMeasure U)→L[ℝ] MatrixFiber rank :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (domainMeasure U) ∞ 1 (hf.toLp f)).comp
    (P.compLpL 1 (domainMeasure U))

private theorem test_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain→ℝ) (hf : MemLp f ∞ (domainMeasure U)) (P : V→L[ℝ] MatrixFiber rank)
    (q : Lp V 1 (domainMeasure U)) :
    Integrable (fun x=>f x • P (q x)) (domainMeasure U) :=
  (memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1 hf
    (Lp.memLp (P.compLpL 1 (domainMeasure U) q)))).congr
      ((P.coeFn_compLpL q).mono fun x hx=>congrArg (f x • ·) hx)

private theorem test_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain→ℝ) (hf : MemLp f ∞ (domainMeasure U)) (P : V→L[ℝ] MatrixFiber rank)
    (q : Lp V 1 (domainMeasure U)) :
    test f hf P q=∫ x,f x • P (q x) ∂domainMeasure U := by
  rw [test,ContinuousLinearMap.comp_apply,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,P.coeFn_compLpL q] with x hf hP
  simp only [ContinuousLinearMap.lsmul_apply,hf,hP]

private def bracketOneU : Lp (CoefficientFiber rank) 2 (domainMeasure U)→L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure U)→L[ℝ]
      Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure U) :=
  HilbertCurvature.bracketBilin.holderL (domainMeasure U) 2 2 1

private theorem bracketOneU_ae (a b : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    bracketOneU a b=ᵐ[domainMeasure U] fun x=>HilbertCurvature.bracketFiber (a x) (b x) :=
  (HilbertCurvature.bracketBilin (rank := rank)).coeFn_holder (r := 1) a b

variable [IsFiniteMeasure (domainMeasure U)]

private def remainder (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)) :
    Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure U) :=
  FiniteMeasureLp.twoToOne (domainMeasure U) F-bracketOneU a a

private theorem remainder_ae (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)) :
    remainder a F=ᵐ[domainMeasure U] fun x=>F x-HilbertCurvature.bracketFiber (a x) (a x) := by
  filter_upwards [Lp.coeFn_sub (FiniteMeasureLp.twoToOne (domainMeasure U) F) (bracketOneU a a),
    FiniteMeasureLp.twoToOne_ae (domainMeasure U) F,bracketOneU_ae a a] with x hs hF hB
  change (FiniteMeasureLp.twoToOne (domainMeasure U) F-bracketOneU a a :
    Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure U)) x=_
  rw [hs]
  change FiniteMeasureLp.twoToOne (domainMeasure U) F x-bracketOneU a a x=_
  rw [hF,hB]

/-- The actual distributional nonlinear curvature is closed under
strong connection L2 and weak curvature L2 convergence. -/
theorem weak_curvature {ι : Type*} {l : Filter ι} [NeBot l]
    {a : ι→Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {F : ι→Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)}
    {a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {F₀ : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)}
    (hcurv : ∀ᶠ n in l,WeakCurvature U (a n) (F n))
    (ha : Tendsto a l (𝓝 a₀))
    (hF : ∀ Z : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U),
      Tendsto (fun n=>inner ℝ (F n) Z) l (𝓝 (inner ℝ F₀ Z))) :
    WeakCurvature U a₀ F₀ := by
  have hbr : Tendsto (fun n=>bracketOneU (a n) (a n)) l (𝓝 (bracketOneU a₀ a₀)) :=
    BilinearLimit.tendsto bracketOneU ha ha
  have hout : WeakCurl U
      (FiniteMeasureLp.twoToOne (domainMeasure U) a₀) (remainder a₀ F₀) := by
    intro φ hφ hs hu i j
    have hm : MemLp φ ∞ (domainMeasure U) :=
      hφ.continuous.memLp_top_of_hasCompactSupport hs (domainMeasure U)
    have hdm (k : Fin 4) : MemLp (fun x=>testDerivative φ x k) ∞ (domainMeasure U) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
        (hs.fderiv_apply ℝ (EuclideanSpace.single k 1)) (domainMeasure U)
    let P (k : Fin 4) := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4=>MatrixFiber rank) k
    let T := (P j).comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4=>CoefficientFiber rank) i)
    let J := (test (fun x=>testDerivative φ x i) (hdm i) (P j)).comp
      (FiniteMeasureLp.twoToOne (domainMeasure U))
    let K := (test (fun x=>testDerivative φ x j) (hdm j) (P i)).comp
      (FiniteMeasureLp.twoToOne (domainMeasure U))
    let B := test φ hm T
    let L := B.comp (FiniteMeasureLp.twoToOne (domainMeasure U))
    have hrem (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
        (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)) :
        B (remainder a F)=L F-B (bracketOneU a a) := by
      rw [remainder,map_sub]
      rfl
    have he : (fun n=>L (F n)) =ᶠ[l] fun n=>-(J (a n)-K (a n))+B (bracketOneU (a n) (a n)) := by
      filter_upwards [hcurv] with n hn
      have hc := WeakCurl.congr hn
        (FiniteMeasureLp.twoToOne_ae (domainMeasure U) (a n)).symm
        (remainder_ae (a n) (F n)).symm
      have hi := (hc φ hφ hs hu i j).2.2.2
      have hi' : J (a n)-K (a n)=-B (remainder (a n) (F n)) := by
        simpa only [J,K,B,P,T,ContinuousLinearMap.comp_apply,test_apply,PiLp.proj_apply] using hi
      rw [hrem] at hi'
      exact (test_equation _ _ _ _).mp hi'
    have hstrong : Tendsto (fun n=>L (F n)) l (𝓝 (-(J a₀-K a₀)+B (bracketOneU a₀ a₀))) :=
      (((((J.continuous.tendsto a₀).comp ha).sub ((K.continuous.tendsto a₀).comp ha)).neg).add
        ((B.continuous.tendsto (bracketOneU a₀ a₀)).comp hbr)).congr' he.symm
    have hid := WeakTimeDerivative.image_eq_of_weak_and_strong L hF hstrong
    have htest : J a₀-K a₀=-B (remainder a₀ F₀) := by
      rw [hrem]
      exact (test_equation _ _ _ _).mpr hid.symm
    refine ⟨test_integrable _ (hdm i) (P j) _,test_integrable _ (hdm j) (P i) _,
      test_integrable φ hm T (remainder a₀ F₀),?_⟩
    simpa only [J,K,B,P,T,ContinuousLinearMap.comp_apply,test_apply,PiLp.proj_apply] using htest
  exact WeakCurl.congr hout (FiniteMeasureLp.twoToOne_ae (domainMeasure U) a₀)
    (remainder_ae a₀ F₀)

end
end YangMillsUniqueness.Spatial.WeakCurvatureWeakLimit
