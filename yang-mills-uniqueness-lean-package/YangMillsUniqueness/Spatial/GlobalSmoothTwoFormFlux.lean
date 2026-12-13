import YangMillsUniqueness.Spatial.GlobalSmoothScalarProduct
import YangMillsUniqueness.Spatial.GlobalH1TwoFormHodge

/-! Actual full global two-form flux and its genuine weak divergence
for smooth bounded coefficients with bounded derivatives. The exact
splitting retains the differentiated metric coefficient. The covariant
product/sum calculation is derived from the same actual weak fields. -/

namespace YangMillsUniqueness.Spatial.GlobalSmoothTwoFormFlux
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit GlobalH1TwoFormHodge
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
abbrev Pair := Fin 4 × Fin 4
abbrev Coefficients := Fin 4 → Fin 4 → Fin 4 → Fin 4 → GlobalSmoothScalarProduct.Data
variable {rank : ℕ} (B : Coefficients)

def flux (F : Values rank) (j l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  ∑ z : Pair,GlobalSmoothScalarProduct.value (B z.1 z.2 j l) (F z.1 z.2)

def fluxGradient (F : Values rank) (D : Gradients rank) (j l : Fin 4) :
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  ∑ z : Pair,GlobalSmoothScalarProduct.gradient (B z.1 z.2 j l) (F z.1 z.2) (D z.1 z.2)

def principal (D : Gradients rank) (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  ∑ j : Fin 4,∑ z : Pair,GlobalSmoothScalarProduct.value (B z.1 z.2 j l) (projection j (D z.1 z.2))

def lower (F : Values rank) (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  ∑ j : Fin 4,∑ z : Pair,BoundedScalarLpOperator.operator ((B z.1 z.2 j l).derivative j) 2 (F z.1 z.2)

def divergence (F : Values rank) (D : Gradients rank) (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  ∑ j : Fin 4,projection j (fluxGradient B F D j l)

theorem divergence_split (F : Values rank) (D : Gradients rank) (l : Fin 4) :
    divergence B F D l=lower B F l+principal B D l := by
  simp only [divergence,fluxGradient,lower,principal,map_sum,GlobalSmoothScalarProduct.project_gradient,Finset.sum_add_distrib]

theorem principal_add (D C : Gradients rank) (l : Fin 4) :
    principal B (fun i k => D i k+C i k) l=principal B D l+principal B C l := by
  simp only [principal,map_add,Finset.sum_add_distrib]

theorem weakGradient_sum {κ : Type*} (s : Finset κ)
    (q : κ → Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : κ → Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hw : ∀ k∈s,WeakGradient univ (q k) (D k)) :
    WeakGradient univ (∑ k∈s,q k : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
      (∑ k∈s,D k : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) := by
  classical
  have h := WeakGradientLinearCalculus.sum s (fun k => (q k : Domain → MatrixFiber rank))
    (fun k => (D k : Domain → CoefficientFiber rank)) hw
  apply SmoothWeakGradient.weakGradient_congr h
  · simpa only [domainMeasure,Measure.restrict_univ] using (HilbertArrayLp.lp_sum_ae volume 2 s q).symm
  · simp only [domainMeasure,Measure.restrict_univ]
    filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 s D] with x hx
    rw [hx]
    apply PiLp.ext
    intro i
    exact (map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i) (fun k => D k x) s).symm

theorem flux_weak (F : Values rank) (D : Gradients rank)
    (hw : ∀ i k,WeakGradient univ (F i k) (D i k)) (j l : Fin 4) :
    WeakGradient univ (flux B F j l) (fluxGradient B F D j l) :=
  weakGradient_sum Finset.univ _ _ (fun z _ => GlobalSmoothScalarProduct.weakGradient
    (B z.1 z.2 j l) (F z.1 z.2) (D z.1 z.2) (hw z.1 z.2))

theorem hasDivergence (F : Values rank) (D : Gradients rank)
    (hw : ∀ i k,WeakGradient univ (F i k) (D i k)) (l : Fin 4) :
    WeakDivergence.HasDivergence univ (GlobalH1TwoFormHodge.column (flux B F) l) (divergence B F D l) :=
  GlobalH1OneFormHodge.weakDiv (GlobalH1TwoFormHodge.column (flux B F) l) (fun j => fluxGradient B F D j l)
    (fun j => GlobalH1TwoFormHodge.column_weak (flux B F) (fluxGradient B F D) (flux_weak B F D hw) j l)

theorem lower_norm_le (F : Values rank) (l : Fin 4) : ‖lower B F l‖≤
    ∑ j : Fin 4,∑ z : Pair,((B z.1 z.2 j l).derivative j).bound*‖F z.1 z.2‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  exact BoundedScalarLpOperator.norm_multiply_le _ 2 _

theorem principal_norm_le (D : Gradients rank) (l : Fin 4) : ‖principal B D l‖≤
    ∑ j : Fin 4,∑ z : Pair,(B z.1 z.2 j l).scalar.bound*‖projection j (D z.1 z.2)‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  exact BoundedScalarLpOperator.norm_multiply_le _ 2 _

theorem covariant_sum {κ : Type*} (s : Finset κ) (a : Domain → CoefficientFiber rank)
    (q : κ → Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (C : κ → Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (h : ∀ k∈s,Gauge.WeakCovariantGauge.HasCovariantGradient univ a (q k) (C k)) :
    Gauge.WeakCovariantGauge.HasCovariantGradient univ a
      (∑ k∈s,q k : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
      (∑ k∈s,C k : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) := by
  classical
  have hw := WeakGradientLinearCalculus.sum s (fun k => (q k : Domain → MatrixFiber rank))
    (fun k x => C k x-WeakNeumannSolver.coefficientBracket (a x) (q k x)) h
  apply SmoothWeakGradient.weakGradient_congr hw
  · simpa only [domainMeasure,Measure.restrict_univ] using (HilbertArrayLp.lp_sum_ae volume 2 s q).symm
  · simp only [domainMeasure,Measure.restrict_univ]
    filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 s q,HilbertArrayLp.lp_sum_ae volume 2 s C] with x hq hC
    rw [hq,hC]
    apply PiLp.ext
    intro i
    change (∑ k∈s,(C k x-WeakNeumannSolver.coefficientBracket (a x) (q k x)) i)=
      (∑ k∈s,C k x) i-⁅a x i,∑ k∈s,q k x⁆
    have hc : (∑ k∈s,C k x) i=∑ k∈s,C k x i :=
      map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i) (fun k => C k x) s
    rw [hc]
    simp only [PiLp.sub_apply,WeakNeumannSolver.coefficientBracket_apply,Ring.lie_def,
      Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

theorem flux_covariant (a : Domain → CoefficientFiber rank) (F : Values rank) (D C : Gradients rank)
    (hw : ∀ i k,WeakGradient univ (F i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[volume] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (j l : Fin 4) : Gauge.WeakCovariantGauge.HasCovariantGradient univ a (flux B F j l) (fluxGradient B F C j l) :=
  covariant_sum Finset.univ a _ _ (fun z _ => GlobalSmoothScalarProduct.covariant_gradient
    (B z.1 z.2 j l) a (F z.1 z.2) (D z.1 z.2) (C z.1 z.2) (hw z.1 z.2) (hC z.1 z.2))

end
end YangMillsUniqueness.Spatial.GlobalSmoothTwoFormFlux
