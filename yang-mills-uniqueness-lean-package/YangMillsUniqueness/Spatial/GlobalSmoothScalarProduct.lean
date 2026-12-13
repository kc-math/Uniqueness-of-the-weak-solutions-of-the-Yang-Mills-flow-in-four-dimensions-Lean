import YangMillsUniqueness.Spatial.CompactScalarGradient
import YangMillsUniqueness.Spatial.GlobalWeakGradientLimit
import YangMillsUniqueness.Spatial.BoundedScalarLpOperator

/-! Genuine global weak scalar product rules, using compact scalar L2
tests rather than finite total Euclidean volume. Bounded scalar and
derivative fields then construct actual value/gradient L2 classes, with
the differentiated scalar retained also in the covariant product rule. -/

namespace YangMillsUniqueness.Spatial.GlobalSmoothScalarProduct
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit WeakCutoff
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem weakGradient_product {f : Domain → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hw : WeakGradient univ q D) :
    WeakGradient univ (fun x => f x • q x) (cutoffGradient f q D) := by
  intro φ hφ hs _hu i
  have hcφ : Continuous (fun x => testDerivative φ x i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcf : Continuous (fun x => testDerivative f x i) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : MemLp (fun x => testDerivative φ x i*f x) 2 (volume : Measure Domain) :=
    (hcφ.mul hf.continuous).memLp_of_hasCompactSupport ((hs.fderiv_apply ℝ _).mul_right)
  have hB : MemLp (fun x => φ x*testDerivative f x i) 2 (volume : Measure Domain) :=
    (hφ.continuous.mul hcf).memLp_of_hasCompactSupport hs.mul_right
  have hC : MemLp (fun x => φ x*f x) 2 (volume : Measure Domain) :=
    (hφ.continuous.mul hf.continuous).memLp_of_hasCompactSupport hs.mul_right
  have hiA := scalarTest_integrable _ hA q
  have hiB := scalarTest_integrable _ hB q
  have hiC : Integrable (fun x => (φ x*f x) • D x i) volume := by
    apply (scalarTest_integrable _ hC (projection i D)).congr
    filter_upwards [projection_ae i D] with x hx
    rw [hx]
  have ht := (hw (fun x => φ x*f x) (hφ.mul hf) hs.mul_right (subset_univ _) i).2.2
  simp only [domainMeasure,Measure.restrict_univ] at ht
  have hte : (∫ x,(testDerivative φ x i*f x) • q x+(φ x*testDerivative f x i) • q x)=
      -(∫ x,(φ x*f x) • D x i) := by
    rw [←ht]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [testDerivative_mul hφ hf,add_smul]
    rw [mul_comm (f x) (testDerivative φ x i)]
    exact add_comm _ _
  rw [integral_add hiA hiB] at hte
  have he₁ : (fun x => testDerivative φ x i • (f x • q x))=
      fun x => (testDerivative φ x i*f x) • q x := by funext x; rw [smul_smul]
  have he₂ : (fun x => φ x • cutoffGradient f q D x i)=
      fun x => (φ x*testDerivative f x i) • q x+(φ x*f x) • D x i := by
    funext x
    simp only [cutoffGradient_apply,smul_add,smul_smul]
  simp only [domainMeasure,Measure.restrict_univ]
  refine ⟨he₁ ▸ hiA,he₂ ▸ hiB.add hiC,?_⟩
  rw [he₁,he₂,integral_add hiB hiC,eq_neg_iff_add_eq_zero,←add_assoc,hte,neg_add_cancel]

structure Data where
  scalar : BoundedScalarLpOperator.Data (volume : Measure Domain)
  smooth : ContDiff ℝ (⊤ : ℕ∞) scalar.value
  derivative : Fin 4 → BoundedScalarLpOperator.Data (volume : Measure Domain)
  derivative_eq : ∀ i x,(derivative i).value x=testDerivative scalar.value x i

variable (d : Data)

def value : Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ] Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  BoundedScalarLpOperator.operator d.scalar 2

def gradient (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  HilbertArrayLp.assemble volume 2 (fun i : Fin 4 => BoundedScalarLpOperator.operator (d.derivative i) 2 q+
    value d (projection i D))

theorem project_gradient (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (i : Fin 4) :
    projection i (gradient d q D)=BoundedScalarLpOperator.operator (d.derivative i) 2 q+value d (projection i D) :=
  HilbertArrayLp.project_assemble volume 2 _ i

theorem value_ae (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    value d q =ᵐ[volume] fun x => d.scalar.value x • q x := BoundedScalarLpOperator.operator_ae d.scalar 2 q

theorem gradient_ae (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) :
    gradient d q D =ᵐ[volume] cutoffGradient d.scalar.value q D := by
  let a := fun i : Fin 4 => BoundedScalarLpOperator.operator (d.derivative i) 2 q
  let b := fun i : Fin 4 => value d (projection i D)
  filter_upwards [HilbertArrayLp.assemble_ae volume 2 (fun i : Fin 4 => a i+b i),
    ae_all_iff.mpr (fun i : Fin 4 => Lp.coeFn_add (a i) (b i)),
    ae_all_iff.mpr (fun i : Fin 4 => BoundedScalarLpOperator.operator_ae (d.derivative i) 2 q),
    ae_all_iff.mpr (fun i : Fin 4 => value_ae d (projection i D)),
    ae_all_iff.mpr (fun i : Fin 4 => projection_ae i D)] with x ha hs hd hm hp
  change gradient d q D x=_ at ha
  rw [ha]
  apply PiLp.ext
  intro i
  change (a i+b i) x=_
  rw [hs i]
  change a i x+b i x=_
  rw [hd i,hm i,hp i,d.derivative_eq]
  rfl

theorem weakGradient (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (hw : WeakGradient univ q D) :
    WeakGradient univ (value d q) (gradient d q D) := by
  apply SmoothWeakGradient.weakGradient_congr (weakGradient_product d.smooth q D hw)
  · simpa only [domainMeasure,Measure.restrict_univ] using (value_ae d q).symm
  · simpa only [domainMeasure,Measure.restrict_univ] using (gradient_ae d q D).symm

theorem norm_gradient_le (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) :
    ‖gradient d q D‖≤∑ i : Fin 4,((d.derivative i).bound*‖q‖+d.scalar.bound*‖projection i D‖) := by
  apply (HilbertArrayLp.norm_assemble_le_sum volume 2 _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (norm_add_le _ _).trans (add_le_add
    (BoundedScalarLpOperator.norm_multiply_le (d.derivative i) 2 q)
    (BoundedScalarLpOperator.norm_multiply_le d.scalar 2 (projection i D)))

theorem covariant_gradient (a : Domain → CoefficientFiber rank)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D C : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hw : WeakGradient univ q D)
    (hC : C =ᵐ[volume] fun x => D x+WeakNeumannSolver.coefficientBracket (a x) (q x)) :
    Gauge.WeakCovariantGauge.HasCovariantGradient univ a (value d q) (gradient d q C) := by
  apply SmoothWeakGradient.weakGradient_congr (weakGradient d q D hw) (EventuallyEq.refl _ _)
  simp only [domainMeasure,Measure.restrict_univ]
  filter_upwards [gradient_ae d q D,gradient_ae d q C,value_ae d q,hC] with x hD hCg hq hC
  rw [hD,hCg,hq]
  apply PiLp.ext
  intro i
  simp only [cutoffGradient_apply,PiLp.sub_apply,WeakNeumannSolver.coefficientBracket_apply]
  rw [hC]
  simp only [PiLp.add_apply,WeakNeumannSolver.coefficientBracket_apply,Ring.lie_def,
    Reuse.mul_real_smul,Reuse.real_smul_mul,smul_sub,smul_add]
  abel

end
end YangMillsUniqueness.Spatial.GlobalSmoothScalarProduct
