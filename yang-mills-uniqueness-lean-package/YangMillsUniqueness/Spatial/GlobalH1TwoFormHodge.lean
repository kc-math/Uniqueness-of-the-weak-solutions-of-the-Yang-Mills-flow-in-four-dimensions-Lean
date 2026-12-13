import YangMillsUniqueness.Spatial.GlobalH1OneFormHodge
import YangMillsUniqueness.Spatial.GlobalWeakGradientUniqueness
import YangMillsUniqueness.Geometry.TwoFormHodgeAlgebra

/-! The exact whole-space Hodge energy identity for genuine skew H1
matrix-valued two-forms. Antisymmetry of the SAME weak derivatives is
derived from that of the values using actual distributional uniqueness.
No derivative-skewness or Hodge estimate is an analytic premise. -/

namespace YangMillsUniqueness.Spatial.GlobalH1TwoFormHodge
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit TwoFormHodgeAlgebra
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}
abbrev Values (rank : ℕ) := Fin 4 → Fin 4 → Lp (MatrixFiber rank) 2 (volume : Measure Domain)
abbrev Gradients (rank : ℕ) := Fin 4 → Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain)

def derivative (D : Gradients rank) (i j k : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  projection k (D i j)

def divergenceEnergy (D : Gradients rank) : ℝ := ∑ j : Fin 4,‖∑ i : Fin 4,derivative D i j i‖^2

def column (F : Values rank) (j : Fin 4) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  HilbertArrayLp.assemble volume 2 (fun i : Fin 4 => F i j)

theorem column_ae (F : Values rank) (j : Fin 4) : column F j =ᵐ[volume]
    fun x => WithLp.toLp 2 (fun i : Fin 4 => F i j x) :=
  HilbertArrayLp.assemble_ae volume 2 _

theorem column_weak (F : Values rank) (D : Gradients rank)
    (hw : ∀ i j,WeakGradient univ (F i j) (D i j)) (i j : Fin 4) :
    WeakGradient univ (fun x => column F j x i) (D i j) := by
  apply SmoothWeakGradient.weakGradient_congr (hw i j) _ (EventuallyEq.refl _ _)
  simp only [domainMeasure,Measure.restrict_univ]
  filter_upwards [column_ae F j] with x hx
  rw [hx]

theorem weakGradient_neg {U : Set Domain} {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank} (h : WeakGradient U q D) :
    WeakGradient U (-q) (-D) := by
  intro φ hφ hs hu i
  obtain ⟨hi,hj,he⟩ := h φ hφ hs hu i
  refine ⟨?_,?_,?_⟩
  · simpa only [Pi.neg_apply,Pi.neg_def,smul_neg] using hi.neg
  · simpa only [Pi.neg_apply,Pi.neg_def,PiLp.neg_apply,smul_neg] using hj.neg
  · simp only [Pi.neg_apply,PiLp.neg_apply,smul_neg,integral_neg,he]

theorem gradient_skew (F : Values rank) (D : Gradients rank)
    (hw : ∀ i j,WeakGradient univ (F i j) (D i j))
    (hF : ∀ i j,F i j=-(F j i)) (i j : Fin 4) : D i j=-(D j i) := by
  have hn : WeakGradient univ (-F j i : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
      (-D j i : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) := by
    apply SmoothWeakGradient.weakGradient_congr (weakGradient_neg (hw j i))
    · simpa only [domainMeasure,Measure.restrict_univ] using (Lp.coeFn_neg (F j i)).symm
    · simpa only [domainMeasure,Measure.restrict_univ] using (Lp.coeFn_neg (D j i)).symm
  rw [←hF i j] at hn
  exact GlobalWeakGradientUniqueness.weakGradient_unique (F i j) (D i j) (-(D j i)) (hw i j) hn

theorem norm_gradient_sq (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) :
    ‖D‖^2=∑ k : Fin 4,‖projection k D‖^2 := by
  have he : HilbertArrayLp.assemble volume 2 (fun k : Fin 4 => projection k D)=D := by
    apply Lp.ext
    filter_upwards [HilbertArrayLp.assemble_ae volume 2 (fun k : Fin 4 => projection k D),
      ae_all_iff.mpr (fun k : Fin 4 => projection_ae k D)] with x hA hP
    rw [hA]
    exact PiLp.ext hP
  rw [←he,HilbertArrayLp.norm_assemble_two_sq]
  rw [he]

theorem column_curl_energy (D : Gradients rank) (hD : ∀ i j,D i j=-(D j i)) :
    (∑ j : Fin 4,∑ i : Fin 4,∑ k : Fin 4,‖projection i (D k j)-projection k (D i j)‖^2)=
      pairEnergy (derivative D) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have he : projection i (D k j)-projection k (D i j)=
      -(derivative D i j k+derivative D j k i) := by
    rw [hD k j,map_neg]
    dsimp only [derivative]
    abel
  rw [he,norm_neg]

theorem gradientEnergy_eq (D : Gradients rank) :
    gradientEnergy (derivative D)=∑ i : Fin 4,∑ j : Fin 4,‖D i j‖^2 := by
  simp only [gradientEnergy,derivative,←norm_gradient_sq]

theorem energy_eq (F : Values rank) (D : Gradients rank)
    (hw : ∀ i j,WeakGradient univ (F i j) (D i j))
    (hF : ∀ i j,F i j=-(F j i)) :
    gradientEnergy (derivative D)=(1/3 : ℝ)*cyclicEnergy (derivative D)+2*divergenceEnergy D := by
  have hcol (j : Fin 4) := GlobalH1OneFormHodge.energy_eq_components (column F j) (fun i => D i j)
    (fun i => column_weak F D hw i j)
  have h := congrArg (fun f : Fin 4 → ℝ => ∑ j : Fin 4,f j) (funext hcol)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have hgrad : (∑ j : Fin 4,∑ i : Fin 4,‖D i j‖^2)=gradientEnergy (derivative D) := by
    simp_rw [norm_gradient_sq]
    rw [Finset.sum_comm]
    rfl
  rw [hgrad,column_curl_energy D (gradient_skew F D hw hF)] at h
  exact hodge_of_column_energy (derivative D) (divergenceEnergy D) h

theorem energy_eq_components (F : Values rank) (D : Gradients rank)
    (hw : ∀ i j,WeakGradient univ (F i j) (D i j))
    (hF : ∀ i j,F i j=-(F j i)) :
    (∑ i : Fin 4,∑ j : Fin 4,‖D i j‖^2)=
      (1/3 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,
        ‖projection k (D i j)+projection i (D j k)+projection j (D k i)‖^2)+
      2*(∑ j : Fin 4,‖∑ i : Fin 4,projection i (D i j)‖^2) := by
  simpa only [gradientEnergy,cyclicEnergy,derivative,divergenceEnergy,←norm_gradient_sq] using energy_eq F D hw hF

end
end YangMillsUniqueness.Spatial.GlobalH1TwoFormHodge
