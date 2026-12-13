import YangMillsUniqueness.Analysis.SupportedL2ZeroExtension
import YangMillsUniqueness.Spatial.WeakGradientZeroLocality

/-! A weak L2 Sobolev pair supported on a closed subset strictly inside
an arbitrary open finite-volume domain extends to a genuine global weak
pair by zero. The gradient support is proved from locality; neither a
zero trace nor a boundary parametrization is supplied. -/

namespace YangMillsUniqueness.Spatial.CompactWeakZeroExtension
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {rank : ℕ} {U K : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem weakGradient (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U q D) (hs : ∀ᵐ x ∂domainMeasure U, x ∉ K → q x = 0) :
    WeakGradient univ (L2ZeroExtension.extend volume U hU.measurableSet q)
      (L2ZeroExtension.extend volume U hU.measurableSet D) := by
  have hd := WeakGradientZeroLocality.gradient_support hU hK q D hw hs
  have hqz := L2ZeroExtension.support volume U hU.measurableSet q hs
  have hDz := L2ZeroExtension.support volume U hU.measurableSet D hd
  have hlocal : WeakGradient U (L2ZeroExtension.extend volume U hU.measurableSet q)
      (L2ZeroExtension.extend volume U hU.measurableSet D) :=
    SmoothWeakGradient.weakGradient_congr hw
      (L2ZeroExtension.extend_ae_restrict volume U hU.measurableSet q).symm
      (L2ZeroExtension.extend_ae_restrict volume U hU.measurableSet D).symm
  have hzero : WeakGradient Kᶜ (fun _ => (0 : MatrixFiber rank))
      (fun _ => (0 : CoefficientFiber rank)) := by
    intro φ _ _ _ i
    simp
  have heq : (fun _ => (0 : MatrixFiber rank)) =ᵐ[domainMeasure Kᶜ]
      L2ZeroExtension.extend volume U hU.measurableSet q := by
    filter_upwards [ae_restrict_of_ae hqz, self_mem_ae_restrict hK.isOpen_compl.measurableSet] with x hx hxK
    exact (hx hxK).symm
  have heD : (fun _ => (0 : CoefficientFiber rank)) =ᵐ[domainMeasure Kᶜ]
      L2ZeroExtension.extend volume U hU.measurableSet D := by
    filter_upwards [ae_restrict_of_ae hDz, self_mem_ae_restrict hK.isOpen_compl.measurableSet] with x hx hxK
    exact (hx hxK).symm
  have hcompl := SmoothWeakGradient.weakGradient_congr hzero heq heD
  refine WeakGradientOpenLocalization.of_open_cover (fun b : Bool => if b then U else Kᶜ)
    (by intro b; cases b; exact hK.isOpen_compl; exact hU) ?_
    (by intro b; cases b; exact hcompl; exact hlocal)
  intro x _
  by_cases hx : x ∈ U
  · exact mem_iUnion.mpr ⟨true, hx⟩
  · exact mem_iUnion.mpr ⟨false, fun hxK => hx (hKU hxK)⟩

end
end YangMillsUniqueness.Spatial.CompactWeakZeroExtension
