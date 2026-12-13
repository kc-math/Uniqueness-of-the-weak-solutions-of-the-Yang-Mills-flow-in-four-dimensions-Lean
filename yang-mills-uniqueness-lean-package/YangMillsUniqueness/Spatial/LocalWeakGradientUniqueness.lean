import YangMillsUniqueness.Spatial.WeakSobolevClosed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness of the weak gradient on an open domain

The actual compact C-infinity scalar tests determine the L2 gradient on
every open finite-volume Euclidean domain. Applying the fundamental
lemma for distributions to the difference of each coordinate identifies
the L2 classes. No extension across the boundary and no approximation
or uniqueness assumption are used.

This is a spatial uniqueness result. Measurability of the gradient of a
time-dependent field remains a separate consequence to construct.
-/

namespace YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

/-- The L2 distributional gradient is unique on an open finite-volume
domain, with precisely the actual compact smooth test family. -/
theorem weakGradient_unique (hU : IsOpen U)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D D' : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hD : WeakGradient U q D) (hD' : WeakGradient U q D') : D = D' := by
  have hi (i : Fin 4) : ∀ᵐ x ∂domainMeasure U, D x i = D' x i := by
    have hDi : Integrable (fun x => D x i) (domainMeasure U) :=
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp'
        (Lp.memLp D)).integrable (by norm_num)
    have hDi' : Integrable (fun x => D' x i) (domainMeasure U) :=
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp'
        (Lp.memLp D')).integrable (by norm_num)
    have hz : ∀ᵐ x ∂domainMeasure U, x ∈ U → D x i - D' x i = 0 := by
      apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hDi.sub hDi').locallyIntegrable.locallyIntegrableOn U)
      intro φ hφ hs hu
      have h₁ := hD φ hφ hs hu i
      have h₂ := hD' φ hφ hs hu i
      have he : (∫ x, φ x • D x i ∂domainMeasure U) =
          ∫ x, φ x • D' x i ∂domainMeasure U :=
        neg_injective (h₁.2.2.symm.trans h₂.2.2)
      change (∫ x, φ x • (D x i - D' x i) ∂domainMeasure U) = 0
      simp_rw [smul_sub]
      rw [integral_sub h₁.2.1 h₂.2.1, he, sub_self]
    filter_upwards [hz, self_mem_ae_restrict hU.measurableSet] with x hx hxu
    exact sub_eq_zero.mp (hx hxu)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact PiLp.ext hx

end
end YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
