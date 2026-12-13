import YangMillsUniqueness.Spatial.CompactChartOperatorEvaluation
import YangMillsUniqueness.Spatial.LocalSmoothScalarMultiplier
import YangMillsUniqueness.Spatial.HilbertArrayLp
import YangMillsUniqueness.Spatial.WeakGradientLinearCalculus
import YangMillsUniqueness.Gauge.WeakCovariantGauge

/-! Bounded scalar multiplication and its genuine weak product rule on
an actual compact chart window. The differentiated scalar is retained.
The same formula also gives the covariant product rule for actual L2
fields; no extension of the scalar across the chart boundary is assumed. -/

namespace YangMillsUniqueness.Spatial.CompactScalarGradient
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable (w : Window)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def scalarField (f : Domain → ℝ) (x : Domain) : V →L[ℝ] V := f x • ContinuousLinearMap.id ℝ V

omit [FiniteDimensional ℝ V] in
theorem scalarField_continuousOn {f : Domain → ℝ} (hf : ContinuousOn f w.chart.source) :
    ContinuousOn (scalarField (V := V) f) w.chart.source := hf.smul continuousOn_const

def bound (f : Domain → ℝ) : ℝ := CompactChartOperator.bound w (scalarField (V := V) f)

omit [FiniteDimensional ℝ V] in
theorem bound_nonneg (f : Domain → ℝ) : 0≤bound (V := V) w f := CompactChartOperator.bound_nonneg _ _

def multiply (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (p : ℝ≥0∞) [Fact (1≤p)] : Lp V p w.sourceMeasure →L[ℝ] Lp V p w.sourceMeasure :=
  CompactChartOperator.multiplyL w (scalarField f) (scalarField_continuousOn w hf) p

theorem multiply_ae (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p w.sourceMeasure) :
    multiply w f hf p q =ᵐ[w.sourceMeasure] fun x => f x • q x := by
  simpa only [multiply,scalarField,smul_apply,ContinuousLinearMap.id_apply] using
    CompactChartOperator.multiplyL_ae w (scalarField f) (scalarField_continuousOn w hf) p q

theorem norm_multiply_le (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p w.sourceMeasure) :
    ‖multiply w f hf p q‖≤bound (V := V) w f*‖q‖ :=
  CompactChartOperator.norm_multiplyL_le w (scalarField f) (scalarField_continuousOn w hf) p q

theorem multiply_mem (L : Submodule ℝ V) (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p w.sourceMeasure)
    (hq : ∀ᵐ x ∂w.sourceMeasure,q x∈L) : ∀ᵐ x ∂w.sourceMeasure,multiply w f hf p q x∈L := by
  filter_upwards [multiply_ae w f hf p q,hq] with x he hx
  rw [he]
  exact L.smul_mem _ hx

omit [FiniteDimensional ℝ V] in
theorem stronglyMeasurable_assemble {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (μ : Measure Domain) (p : ℝ≥0∞) [Fact (1≤p)] (q : α → ι → Lp V p μ)
    (hq : ∀ i,StronglyMeasurable (fun t => q t i)) :
    StronglyMeasurable (fun t => HilbertArrayLp.assemble μ p (q t)) := by
  have hi (i : ι) : StronglyMeasurable (fun t => (HilbertArrayLp.single (V := V) i).compLpL p μ (q t i)) :=
    ((HilbertArrayLp.single (V := V) i).compLpL p μ).continuous.comp_stronglyMeasurable (hq i)
  have hs : StronglyMeasurable (fun t => ∑ i : ι,(HilbertArrayLp.single (V := V) i).compLpL p μ (q t i)) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun i _ => hi i)
  have he : (fun t => HilbertArrayLp.assemble μ p (q t))=
      fun t => ∑ i : ι,(HilbertArrayLp.single (V := V) i).compLpL p μ (q t i) :=
    funext (fun t => HilbertArrayLp.assemble_eq_sum μ p (q t))
  rw [he]
  exact hs

variable {rank : ℕ} (f : Domain → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f w.chart.source)

include hf in
theorem derivative_continuousOn (i : Fin 4) :
    ContinuousOn (fun x => testDerivative f x i) w.chart.source :=
  (hf.continuousOn_fderiv_of_isOpen w.chart.open_source (by simp)).clm_apply continuousOn_const

def project (i : Fin 4) : Lp (CoefficientFiber rank) 2 w.sourceMeasure →L[ℝ] Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL 2 w.sourceMeasure

theorem project_ae (i : Fin 4) (D : Lp (CoefficientFiber rank) 2 w.sourceMeasure) :
    project w i D =ᵐ[w.sourceMeasure] fun x => D x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL D

def gradient (q : Lp (MatrixFiber rank) 2 w.sourceMeasure)
    (D : Lp (CoefficientFiber rank) 2 w.sourceMeasure) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  HilbertArrayLp.assemble w.sourceMeasure 2 (fun i =>
    multiply w (fun x => testDerivative f x i) (derivative_continuousOn w f hf i) 2 q+
    multiply w f hf.continuousOn 2 (project w i D))

theorem gradient_ae (q : Lp (MatrixFiber rank) 2 w.sourceMeasure)
    (D : Lp (CoefficientFiber rank) 2 w.sourceMeasure) :
    gradient w f hf q D =ᵐ[w.sourceMeasure] WeakCutoff.cutoffGradient f q D := by
  let a := fun i => multiply w (fun x => testDerivative f x i) (derivative_continuousOn w f hf i) 2 q
  let b := fun i => multiply w f hf.continuousOn 2 (project w i D)
  filter_upwards [HilbertArrayLp.assemble_ae w.sourceMeasure 2 (fun i => a i+b i),
    ae_all_iff.mpr (fun i => Lp.coeFn_add (a i) (b i)),
    ae_all_iff.mpr (fun i => multiply_ae w (fun x => testDerivative f x i) (derivative_continuousOn w f hf i) 2 q),
    ae_all_iff.mpr (fun i => multiply_ae w f hf.continuousOn 2 (project w i D)),
    ae_all_iff.mpr (fun i => project_ae w i D)] with x ha hs hd hm hp
  change gradient w f hf q D x=_ at ha
  rw [ha]
  apply PiLp.ext
  intro i
  change (a i+b i) x=WeakCutoff.cutoffGradient f q D x i
  rw [hs i]
  change a i x+b i x=_
  rw [hd i,hm i,hp i]
  rfl

theorem weakGradient (q : Lp (MatrixFiber rank) 2 w.sourceMeasure)
    (D : Lp (CoefficientFiber rank) 2 w.sourceMeasure) (hw : WeakGradient w.U q D) :
    WeakGradient w.U (multiply w f hf.continuousOn 2 q) (gradient w f hf q D) := by
  letI : IsFiniteMeasure (domainMeasure w.U) := w.source_finite
  apply SmoothWeakGradient.weakGradient_congr
    (LocalSmoothScalarMultiplier.weakGradient_product w.open_patch (hf.mono w.patch_source)
      (Lp.memLp q) (Lp.memLp D) hw)
    (multiply_ae w f hf.continuousOn 2 q).symm (gradient_ae w f hf q D).symm

theorem norm_gradient_le (q : Lp (MatrixFiber rank) 2 w.sourceMeasure)
    (D : Lp (CoefficientFiber rank) 2 w.sourceMeasure) :
    ‖gradient w f hf q D‖≤∑ i : Fin 4,
      (bound (V := MatrixFiber rank) w (fun x => testDerivative f x i)*‖q‖+
        bound (V := MatrixFiber rank) w f*‖project w i D‖) := by
  apply (HilbertArrayLp.norm_assemble_le_sum w.sourceMeasure 2 _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (norm_add_le _ _).trans (add_le_add
    (norm_multiply_le w _ (derivative_continuousOn w f hf i) 2 q)
    (norm_multiply_le w f hf.continuousOn 2 (project w i D)))

theorem covariant_gradient (a : Domain → CoefficientFiber rank)
    (q : Lp (MatrixFiber rank) 2 w.sourceMeasure)
    (D C : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (hw : WeakGradient w.U q D)
    (hC : C =ᵐ[w.sourceMeasure] fun x => D x+WeakNeumannSolver.coefficientBracket (a x) (q x)) :
    Gauge.WeakCovariantGauge.HasCovariantGradient w.U a (multiply w f hf.continuousOn 2 q)
      (gradient w f hf q C) := by
  apply SmoothWeakGradient.weakGradient_congr (weakGradient w f hf q D hw) (EventuallyEq.refl _ _)
  filter_upwards [gradient_ae w f hf q D,gradient_ae w f hf q C,
    multiply_ae w f hf.continuousOn 2 q,hC] with x hD hCgrad hq hC
  rw [hD,hCgrad,hq]
  apply PiLp.ext
  intro i
  simp only [WeakCutoff.cutoffGradient_apply,PiLp.sub_apply,
    WeakNeumannSolver.coefficientBracket_apply]
  rw [hC]
  simp only [PiLp.add_apply,WeakNeumannSolver.coefficientBracket_apply, Ring.lie_def,
    Reuse.mul_real_smul, Reuse.real_smul_mul, smul_sub, smul_add]
  abel

theorem sum_covariant {κ : Type*} (s : Finset κ) (a : Domain → CoefficientFiber rank)
    (q : κ → Lp (MatrixFiber rank) 2 w.sourceMeasure)
    (C : κ → Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (h : ∀ m∈s,Gauge.WeakCovariantGauge.HasCovariantGradient w.U a (q m) (C m)) :
    Gauge.WeakCovariantGauge.HasCovariantGradient w.U a
      (∑ m∈s,q m : Lp (MatrixFiber rank) 2 w.sourceMeasure)
      (∑ m∈s,C m : Lp (CoefficientFiber rank) 2 w.sourceMeasure) := by
  classical
  have hw := WeakGradientLinearCalculus.sum s (fun m => (q m : Domain → MatrixFiber rank))
    (fun m x => C m x-WeakNeumannSolver.coefficientBracket (a x) (q m x)) h
  apply SmoothWeakGradient.weakGradient_congr hw (HilbertArrayLp.lp_sum_ae w.sourceMeasure 2 s q).symm
  filter_upwards [HilbertArrayLp.lp_sum_ae w.sourceMeasure 2 s q,
    HilbertArrayLp.lp_sum_ae w.sourceMeasure 2 s C] with x hq hC
  rw [hq,hC]
  apply PiLp.ext
  intro i
  change (∑ m∈s,(C m x-WeakNeumannSolver.coefficientBracket (a x) (q m x)) i)=
    (∑ m∈s,C m x) i-⁅a x i,∑ m∈s,q m x⁆
  have hc : (∑ m∈s,C m x) i=∑ m∈s,C m x i :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i) (fun m => C m x) s
  rw [hc]
  simp only [PiLp.sub_apply,WeakNeumannSolver.coefficientBracket_apply,Ring.lie_def,
    Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]

end
end YangMillsUniqueness.Spatial.CompactScalarGradient
