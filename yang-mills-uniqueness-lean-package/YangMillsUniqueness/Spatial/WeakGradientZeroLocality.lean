import YangMillsUniqueness.Spatial.OpenWeakGradientSubspace
import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization

/-! The actual L2 weak gradient vanishes on an open set where its value
vanishes almost everywhere. Consequently a closed support for the value
also supports the gradient. No boundary trace is assumed. -/

namespace YangMillsUniqueness.Spatial.WeakGradientZeroLocality
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

theorem gradient_zero {V : Set Domain} [IsFiniteMeasure (domainMeasure V)]
    (hV : IsOpen V) (q : Domain → MatrixFiber rank) (D : Domain → CoefficientFiber rank)
    (hq : MemLp q 2 (domainMeasure V)) (hD : MemLp D 2 (domainMeasure V))
    (hw : WeakGradient V q D) (hz : ∀ᵐ x ∂domainMeasure V, q x = 0) :
    ∀ᵐ x ∂domainMeasure V, D x = 0 := by
  have hw' : WeakGradient V (hq.toLp q) (hD.toLp D) :=
    SmoothWeakGradient.weakGradient_congr hw hq.coeFn_toLp.symm hD.coeFn_toLp.symm
  have hq' : ∀ᵐ x ∂domainMeasure V, hq.toLp q x ∈ (⊥ : Submodule ℝ (MatrixFiber rank)) := by
    filter_upwards [hq.coeFn_toLp, hz] with x hx hxz
    simpa only [Submodule.mem_bot, hx] using hxz
  have hd' := OpenWeakGradientSubspace.gradient_mem V (⊥ : Submodule ℝ (MatrixFiber rank))
    hV (hq.toLp q) (hD.toLp D) hw' hq'
  filter_upwards [hD.coeFn_toLp, hd'] with x hx hm
  apply PiLp.ext
  intro i
  have hi : hD.toLp D x i = 0 := by simpa only [Submodule.mem_bot] using hm i
  simpa only [hx, PiLp.zero_apply] using hi

theorem gradient_support {U K : Set Domain} [IsFiniteMeasure (domainMeasure U)]
    (hU : IsOpen U) (hK : IsClosed K)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U q D) (hs : ∀ᵐ x ∂domainMeasure U, x ∉ K → q x = 0) :
    ∀ᵐ x ∂domainMeasure U, x ∉ K → D x = 0 := by
  let V := U ∩ Kᶜ
  have hV : IsOpen V := hU.inter hK.isOpen_compl
  have hVU : V ⊆ U := inter_subset_left
  have hμ : domainMeasure V ≤ domainMeasure U := Measure.restrict_mono hVU le_rfl
  letI : IsFiniteMeasure (domainMeasure V) := isFiniteMeasure_of_le (domainMeasure U) hμ
  have hz : ∀ᵐ x ∂domainMeasure V, q x = 0 := by
    filter_upwards [hs.filter_mono (ae_mono hμ), self_mem_ae_restrict hV.measurableSet] with x hx hxV
    exact hx hxV.2
  have hd := gradient_zero hV q D ((Lp.memLp q).mono_measure hμ)
    ((Lp.memLp D).mono_measure hμ) (WeakGradientOpenLocalization.restrict hw hVU) hz
  have hd' : ∀ᵐ x ∂volume, x ∈ V → D x = 0 :=
    (ae_restrict_iff' hV.measurableSet).mp hd
  filter_upwards [ae_restrict_of_ae hd', self_mem_ae_restrict hU.measurableSet] with x hx hxU
  intro hxK
  exact hx ⟨hxU, hxK⟩

end
end YangMillsUniqueness.Spatial.WeakGradientZeroLocality
