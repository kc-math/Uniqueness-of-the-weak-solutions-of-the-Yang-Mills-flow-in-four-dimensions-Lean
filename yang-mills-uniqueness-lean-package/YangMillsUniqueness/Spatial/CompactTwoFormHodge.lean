import YangMillsUniqueness.Spatial.GlobalH1TwoFormHodge
import YangMillsUniqueness.Spatial.WeakCutoff

/-! Genuine compact localization of a weak two-form. The cutoff PRODUCT
has global weak derivatives with the full differentiated-cutoff term.
Its exact Hodge identity follows from the same assembled L2 classes. -/

namespace YangMillsUniqueness.Spatial.CompactTwoFormHodge
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit WeakCutoff
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}
abbrev Values (rank : ℕ) (U : Set Domain) := Fin 4 → Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U)
abbrev Gradients (rank : ℕ) (U : Set Domain) := Fin 4 → Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U)

variable (hU : MeasurableSet U) {χ : Domain → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχU : tsupport χ⊆U)
    (hχbound : ∀ x∈U,‖χ x‖≤1) {L : ℝ} (hL : 0≤L)
    (hdχ : ∀ x∈U,‖scalarGradient χ x‖≤L)

def value (F : Values rank U) (i j : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  cutoffValueLp hU hχ.continuous hχU (Lp.memLp (F i j)) hχbound

def gradient (F : Values rank U) (D : Gradients rank U) (i j : Fin 4) :
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  cutoffGradientLp hU (hχ.of_le (by simp)) hχU (Lp.memLp (F i j)) (Lp.memLp (D i j)) hχbound hL hdχ

theorem value_ae (F : Values rank U) (i j : Fin 4) : value hU hχ hχU hχbound F i j =ᵐ[volume]
    fun x => χ x • F i j x := cutoffValueLp_ae hU hχ.continuous hχU _ hχbound

theorem gradient_ae (F : Values rank U) (D : Gradients rank U) (i j : Fin 4) :
    gradient hU hχ hχU hχbound hL hdχ F D i j =ᵐ[volume]
      fun x => WithLp.toLp 2 (fun k : Fin 4 => testDerivative χ x k • F i j x+χ x • D i j x k) :=
  cutoffGradientLp_ae hU (hχ.of_le (by simp)) hχU _ _ hχbound hL hdχ

theorem weak [IsFiniteMeasure (domainMeasure U)] (hsχ : HasCompactSupport χ)
    (F : Values rank U) (D : Gradients rank U)
    (hw : ∀ i j,WeakGradient U (F i j) (D i j)) (i j : Fin 4) :
    WeakGradient univ (value hU hχ hχU hχbound F i j) (gradient hU hχ hχU hχbound hL hdχ F D i j) :=
  weakGradient_cutoffLp hU hχ hsχ hχU _ _ (hw i j) hχbound hL hdχ

theorem value_skew (F : Values rank U) (hF : ∀ i j,F i j=-(F j i)) (i j : Fin 4) :
    value hU hχ hχU hχbound F i j=-(value hU hχ hχU hχbound F j i) := by
  have hs : ∀ᵐ x ∂domainMeasure U,F i j x=-(F j i x) := by
    rw [hF i j]
    exact Lp.coeFn_neg (F j i)
  have hsg : ∀ᵐ x ∂volume,x∈U → F i j x=-(F j i x) := (ae_restrict_iff' hU).mp hs
  apply Lp.ext
  filter_upwards [value_ae hU hχ hχU hχbound F i j,value_ae hU hχ hχU hχbound F j i,
    Lp.coeFn_neg (value hU hχ hχU hχbound F j i),hsg] with x hi hj hn hx
  rw [hi,hn]
  change χ x • F i j x=-(value hU hχ hχU hχbound F j i x)
  rw [hj]
  by_cases hxu : x∈U
  · rw [hx hxu,smul_neg]
  · have hz : χ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hxu (hχU ht))
    rw [hz,zero_smul,zero_smul,neg_zero]

theorem energy_eq [IsFiniteMeasure (domainMeasure U)] (hsχ : HasCompactSupport χ)
    (F : Values rank U) (D : Gradients rank U)
    (hw : ∀ i j,WeakGradient U (F i j) (D i j)) (hF : ∀ i j,F i j=-(F j i)) :
    (∑ i : Fin 4,∑ j : Fin 4,‖gradient hU hχ hχU hχbound hL hdχ F D i j‖^2)=
      (1/3 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,
        ‖projection k (gradient hU hχ hχU hχbound hL hdχ F D i j)+
          projection i (gradient hU hχ hχU hχbound hL hdχ F D j k)+
          projection j (gradient hU hχ hχU hχbound hL hdχ F D k i)‖^2)+
      2*(∑ j : Fin 4,‖∑ i : Fin 4,projection i (gradient hU hχ hχU hχbound hL hdχ F D i j)‖^2) :=
  GlobalH1TwoFormHodge.energy_eq_components (value hU hχ hχU hχbound F)
    (gradient hU hχ hχU hχbound hL hdχ F D) (weak hU hχ hχU hχbound hL hdχ hsχ F D hw)
    (value_skew hU hχ hχU hχbound F hF)

theorem derivative_ae (F : Values rank U) (D : Gradients rank U) (i j k : Fin 4) :
    projection k (gradient hU hχ hχU hχbound hL hdχ F D i j) =ᵐ[volume]
      fun x => testDerivative χ x k • F i j x+χ x • D i j x k := by
  filter_upwards [projection_ae k (gradient hU hχ hχU hχbound hL hdχ F D i j),
    gradient_ae hU hχ hχU hχbound hL hdχ F D i j] with x hp hg
  rw [hp,hg]

theorem cyclic_ae (F : Values rank U) (D : Gradients rank U) (i j k : Fin 4) :
    (projection k (gradient hU hχ hχU hχbound hL hdχ F D i j)+
      projection i (gradient hU hχ hχU hχbound hL hdχ F D j k)+
      projection j (gradient hU hχ hχU hχbound hL hdχ F D k i) : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) =ᵐ[volume]
    fun x => χ x • (D i j x k+D j k x i+D k i x j)+
      (testDerivative χ x k • F i j x+testDerivative χ x i • F j k x+testDerivative χ x j • F k i x) := by
  filter_upwards [Lp.coeFn_add (projection k (gradient hU hχ hχU hχbound hL hdχ F D i j)+
      projection i (gradient hU hχ hχU hχbound hL hdχ F D j k))
      (projection j (gradient hU hχ hχU hχbound hL hdχ F D k i)),
    Lp.coeFn_add (projection k (gradient hU hχ hχU hχbound hL hdχ F D i j))
      (projection i (gradient hU hχ hχU hχbound hL hdχ F D j k)),
    derivative_ae hU hχ hχU hχbound hL hdχ F D i j k,
    derivative_ae hU hχ hχU hχbound hL hdχ F D j k i,
    derivative_ae hU hχ hχU hχbound hL hdχ F D k i j] with x hA hB h₁ h₂ h₃
  rw [hA]
  change (projection k (gradient hU hχ hχU hχbound hL hdχ F D i j)+
    projection i (gradient hU hχ hχU hχbound hL hdχ F D j k)) x+
    projection j (gradient hU hχ hχU hχbound hL hdχ F D k i) x=_
  rw [hB]
  change projection k (gradient hU hχ hχU hχbound hL hdχ F D i j) x+
    projection i (gradient hU hχ hχU hχbound hL hdχ F D j k) x+
    projection j (gradient hU hχ hχU hχbound hL hdχ F D k i) x=_
  rw [h₁,h₂,h₃]
  simp only [smul_add]
  abel

theorem divergence_ae (F : Values rank U) (D : Gradients rank U) (j : Fin 4) :
    (∑ i : Fin 4,projection i (gradient hU hχ hχU hχbound hL hdχ F D i j) : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) =ᵐ[volume]
    fun x => χ x • (∑ i : Fin 4,D i j x i)+∑ i : Fin 4,testDerivative χ x i • F i j x := by
  filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ
      (fun i : Fin 4 => projection i (gradient hU hχ hχU hχbound hL hdχ F D i j)),
    ae_all_iff.mpr (fun i : Fin 4 => derivative_ae hU hχ hχU hχbound hL hdχ F D i j i)] with x hs hd
  rw [hs]
  simp only [Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd i,add_comm]

end
end YangMillsUniqueness.Spatial.CompactTwoFormHodge
