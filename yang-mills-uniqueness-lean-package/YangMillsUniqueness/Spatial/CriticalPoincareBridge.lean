import YangMillsUniqueness.Spatial.WeakSobolevNeumann
import YangMillsUniqueness.Spatial.SmoothWeakGradient
import Mathlib.MeasureTheory.Integral.Average

/-!
# The strong critical bound supplies the alignment inequality

The mean-zero L2-to-L4 bound is transported to the genuine centered raw
fields used in Coulomb alignment. The centred field has its actual weak
gradient, and its L4 representative is identified by a.e. equality.
There is no extra critical inequality or smooth-density premise here.
-/

namespace YangMillsUniqueness.Spatial.CriticalPoincareBridge
noncomputable section
open MeasureTheory Geometry Filter Set
open WeakCoulombAlignment WeakSobolevNeumann
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

/-- Subtracting an actual spatial constant preserves the weak gradient.
The constant's weak equation comes from ordinary integration by parts. -/
theorem weakGradient_sub_const {U : Set Domain}
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hweak : WeakGradient U q D) (c : MatrixFiber rank) :
    WeakGradient U (fun x => q x - c) D := by
  have hconst := SmoothWeakGradient.weakGradient_coordinateGradient
    (f := fun _ : Domain => c) contDiff_const U
  intro φ hφ hs hu i
  obtain ⟨hqi, hDi, heq⟩ := hweak φ hφ hs hu i
  obtain ⟨hci, _hz, hc⟩ := hconst φ hφ hs hu i
  have hc0 : (∫ x, testDerivative φ x i • c ∂domainMeasure U) = 0 := by
    simpa only [SmoothWeakGradient.coordinateGradient_apply, fderiv_const_apply,
      zero_apply, smul_zero, integral_zero, neg_zero] using hc
  refine ⟨?_, hDi, ?_⟩
  · simpa only [Pi.sub_def, smul_sub] using hqi.sub hci
  · simp_rw [smul_sub]
    rw [integral_sub hqi hci, hc0, sub_zero]
    exact heq

variable (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

/-- Centering by the genuine spatial average gives integral zero,
including when the finite domain measure is zero. -/
theorem integral_sub_spatialMean (q : Domain → MatrixFiber rank) :
    (∫ x, q x - spatialMean U q ∂domainMeasure U) = 0 := by
  simpa only [average_eq, spatialMean] using integral_sub_average (domainMeasure U) q

/-- The strong mean-zero critical bound implies the exact conditional
representative formulation consumed by initial alignment and stability.
The constant is unchanged, and no positive-volume hypothesis is needed. -/
theorem criticalPoincareSobolev_of_strong {C : ℝ}
    (hstrong : StrongCriticalBound (rank := rank) U C) :
    CriticalPoincareSobolev (rank := rank) U C := by
  intro q D v hq _hqi hweak hv
  have hm : MemLp (fun x => q x - spatialMean U q) 2 (domainMeasure U) :=
    hq.sub (memLp_const _)
  let w : Lp (MatrixFiber rank) 2 (domainMeasure U) :=
    hm.toLp (fun x => q x - spatialMean U q)
  have hw : w =ᵐ[domainMeasure U] fun x => q x - spatialMean U q := hm.coeFn_toLp
  have hgrad : WeakGradient U w D :=
    SmoothWeakGradient.weakGradient_congr
      (weakGradient_sub_const hweak (spatialMean U q)) hw.symm (EventuallyEq.refl _ _)
  have hmean : (∫ x, w x ∂domainMeasure U) = 0 :=
    (integral_congr_ae hw).trans (integral_sub_spatialMean U q)
  have hbound := (hstrong w D hgrad hmean).2
  rw [Lp.norm_def, eLpNorm_congr_ae (hv.trans hw.symm)]
  exact hbound

end
end YangMillsUniqueness.Spatial.CriticalPoincareBridge
