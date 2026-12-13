import YangMillsUniqueness.Analysis.ZeroMeanTimeTestPrimitive
import YangMillsUniqueness.Analysis.UnitIntegralTimeTest
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A continuous scalar field with zero weak time derivative is constant

Actual compact smooth zero-mean tests have actual compact smooth
primitives. Normalizing an arbitrary test by an actual unit-integral
test identifies the distribution with a constant. The fundamental lemma
and continuity retain both endpoints of the closed time interval.
-/

namespace YangMillsUniqueness.WeakTimeZeroConstant
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

private theorem sub_multiple_test {T : ℝ} {ψ χ : ℝ → ℝ}
    (hψ : Model.IsTimeTest T ψ) (hχ : Model.IsTimeTest T χ) (a : ℝ) :
    Model.IsTimeTest T (fun t => ψ t-a*χ t) := by
  refine ⟨hψ.1.sub (contDiff_const.mul hχ.1),hψ.2.1.sub hχ.2.1.mul_left,?_⟩
  have hs : Function.support (fun t => ψ t-a*χ t) ⊆ tsupport ψ ∪ tsupport χ := by
    intro t ht
    by_cases hp : t ∈ tsupport ψ
    · exact Or.inl hp
    · right
      by_contra hc
      exact ht (by
        change ψ t-a*χ t=0
        rw [image_eq_zero_of_notMem_tsupport hp,image_eq_zero_of_notMem_tsupport hc]
        ring)
  exact (closure_minimal hs ((isClosed_tsupport ψ).union (isClosed_tsupport χ))).trans
    (union_subset hψ.2.2 hχ.2.2)

private theorem integral_Icc_test_mul_eq {T : ℝ} {ψ : ℝ → ℝ}
    (hψ : Model.IsTimeTest T ψ) (g : ℝ → ℝ) :
    (∫ t in Icc 0 T, ψ t*g t)=∫ t,ψ t*g t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hzero : ψ t=0 := image_eq_zero_of_notMem_tsupport (fun hs =>
    ht ⟨(hψ.2.2 hs).1.le,(hψ.2.2 hs).2.le⟩)
  rw [hzero,zero_mul]

theorem eq_initial {T : ℝ} (hT : 0<T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (hweak : ∀ η, Model.IsTimeTest T η → (∫ t in Icc 0 T, f t*deriv η t)=0) :
    ∀ t ∈ Icc 0 T, f t=f 0 := by
  obtain ⟨χ,hχ,hχone⟩ := UnitIntegralTimeTest.exists_unit_integral hT
  let C := ∫ t in Icc 0 T, f t*χ t
  have hχInt : Integrable χ := hχ.1.continuous.integrable_of_hasCompactSupport hχ.2.1
  have hfχ : IntegrableOn (fun t => f t*χ t) (Icc 0 T) :=
    (hf.mul hχ.1.continuous.continuousOn).integrableOn_Icc
  have hpair (ψ : ℝ → ℝ) (hψ : Model.IsTimeTest T ψ) :
      (∫ t in Icc 0 T, f t*ψ t)=(∫ t,ψ t)*C := by
    have hψInt : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
    have hfψ : IntegrableOn (fun t => f t*ψ t) (Icc 0 T) :=
      (hf.mul hψ.1.continuous.continuousOn).integrableOn_Icc
    have hmean : (∫ t,ψ t-(∫ s,ψ s)*χ t)=0 := by
      rw [integral_sub hψInt (hχInt.const_mul _),integral_const_mul,hχone]
      ring
    obtain ⟨η,hη,hder⟩ := ZeroMeanTimeTestPrimitive.exists_primitive
      (fun t => ψ t-(∫ s,ψ s)*χ t) (sub_multiple_test hψ hχ _) hmean
    have he : (∫ t in Icc 0 T, f t*ψ t)-(∫ t,ψ t)*C=0 := by
      calc
        _ = ∫ t in Icc 0 T, f t*ψ t-(∫ s,ψ s)*(f t*χ t) := by
          rw [integral_sub hfψ (hfχ.const_mul _),integral_const_mul]
        _ = ∫ t in Icc 0 T, f t*deriv η t := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t => by
            dsimp only
            rw [hder t]
            ring
        _ = 0 := hweak η hη
    linarith
  have hsub : Ioo (0 : ℝ) T ⊆ Icc 0 T := fun _ ht => ⟨ht.1.le,ht.2.le⟩
  have hlocal : LocallyIntegrableOn (fun t => f t-C) (Ioo 0 T) :=
    ((hf.mono hsub).sub continuousOn_const).locallyIntegrableOn measurableSet_Ioo
  have hae : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → f t-C=0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal (by
      intro ψ hψdiff hψcompact hψsupport
      have hψ : Model.IsTimeTest T ψ := ⟨hψdiff,hψcompact,hψsupport⟩
      have hψInt : Integrable ψ := hψdiff.continuous.integrable_of_hasCompactSupport hψcompact
      have hfψ : IntegrableOn (fun t => f t*ψ t) (Icc 0 T) :=
        (hf.mul hψdiff.continuous.continuousOn).integrableOn_Icc
      have hIcc : (∫ t in Icc 0 T, ψ t*(f t-C))=0 := by
        calc
          _ = ∫ t in Icc 0 T, f t*ψ t-C*ψ t := by
            apply integral_congr_ae
            exact Eventually.of_forall fun _ => by ring
          _ = (∫ t in Icc 0 T, f t*ψ t)-C*(∫ t in Icc 0 T,ψ t) := by
            rw [integral_sub hfψ ((hψInt.restrict (s := Icc 0 T)).const_mul C),integral_const_mul]
          _ = 0 := by rw [hpair ψ hψ,UnitIntegralTimeTest.integral_Icc_eq hψ]; ring
      change (∫ t,ψ t*(f t-C))=0
      exact (integral_Icc_test_mul_eq hψ (fun t => f t-C)).symm.trans hIcc)
  have hae' : f =ᵐ[volume.restrict (Ioo 0 T)] fun _ => C := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact hae.mono fun t ht hmem => sub_eq_zero.mp (ht hmem)
  have hopen : EqOn f (fun _ => C) (Ioo 0 T) :=
    Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo (hf.mono hsub) continuousOn_const
  have hclosed : EqOn f (fun _ => C) (Icc 0 T) :=
    hopen.of_subset_closure hf continuousOn_const hsub (by rw [closure_Ioo (ne_of_lt hT)])
  intro t ht
  exact (hclosed ht).trans (hclosed ⟨le_rfl,hT.le⟩).symm

end
end YangMillsUniqueness.WeakTimeZeroConstant
