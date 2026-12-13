import YangMillsUniqueness.Geometry.WeakNormalBallCharacterization
import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment

/-!
# Subtraction of actual weak normal Coulomb fields

Both weak derivative and full boundary-sensitive test identities are
linear in the fields. The statements below identify the actual L2
representatives, including their almost-everywhere subtraction rules.
-/

namespace YangMillsUniqueness.Spatial.WeakCoulombSubtraction

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment Geometry.WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ}

theorem weakGradient_sub {U : Set Domain}
    {q v : Domain → MatrixFiber rank} {D G : Domain → CoefficientFiber rank}
    (hq : WeakGradient U q D) (hv : WeakGradient U v G) : WeakGradient U (q-v) (D-G) := by
  intro φ hφ hs hu i
  obtain ⟨hi₁, hi₂, he⟩ := hq φ hφ hs hu i
  obtain ⟨hj₁, hj₂, hf⟩ := hv φ hφ hs hu i
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Pi.sub_def, smul_sub] using hi₁.sub hj₁
  · simpa only [Pi.sub_def, PiLp.sub_apply, smul_sub] using hi₂.sub hj₂
  · simp only [Pi.sub_apply, PiLp.sub_apply, smul_sub]
    rw [integral_sub hi₁ hj₁, integral_sub hi₂ hj₂, he, hf]
    abel

theorem weakGradient_lp_sub {U : Set Domain}
    (q v : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D G : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hq : WeakGradient U q D) (hv : WeakGradient U v G) :
    WeakGradient U (q-v : Lp (MatrixFiber rank) 2 (domainMeasure U))
      (D-G : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :=
  SmoothWeakGradient.weakGradient_congr (weakGradient_sub hq hv)
    (Lp.coeFn_sub q v).symm (Lp.coeFn_sub D G).symm

theorem weakNormalCoulomb_congr {U : Set Domain} {a b : Domain → CoefficientFiber rank}
    (ha : WeakNormalCoulomb U a) (he : a =ᵐ[domainMeasure U] b) : WeakNormalCoulomb U b := by
  intro v G htest hI
  have hinner : (fun x => inner ℝ (a x) (G x)) =ᵐ[domainMeasure U] fun x => inner ℝ (b x) (G x) :=
    he.mono (fun x hx => by change inner ℝ (a x) (G x) = _; rw [hx])
  exact (integral_congr_ae hinner).symm.trans (ha v G htest (hI.congr hinner.symm))

theorem weakNormalCoulomb_sub {U : Set Domain} {a b : Domain → CoefficientFiber rank}
    (ha : MemLp a 2 (domainMeasure U)) (hb : MemLp b 2 (domainMeasure U))
    (hCa : WeakNormalCoulomb U a) (hCb : WeakNormalCoulomb U b) : WeakNormalCoulomb U (a-b) := by
  intro v G htest _
  have hi := integrable_inner_of_memLp_two (domainMeasure U) ha htest.gradient_memLp
  have hj := integrable_inner_of_memLp_two (domainMeasure U) hb htest.gradient_memLp
  simp only [Pi.sub_apply, inner_sub_left]
  rw [integral_sub hi hj, hCa v G htest hi, hCb v G htest hj, sub_self]

theorem coefficientField_sub_ae {c : Domain} {r : ℝ}
    (q v : Values (rank := rank) c r) :
    coefficientField (fun i => q i - v i) =ᵐ[domainMeasure (Metric.ball c r)]
      fun x => coefficientField q x - coefficientField v x := by
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_sub (q i) (v i))] with x hx
  apply PiLp.ext
  intro i
  exact hx i

theorem weakNormalCoulomb_values_sub {c : Domain} {r : ℝ}
    (q v : Values (rank := rank) c r)
    (hq : WeakNormalCoulomb (Metric.ball c r) (coefficientField q))
    (hv : WeakNormalCoulomb (Metric.ball c r) (coefficientField v)) :
    WeakNormalCoulomb (Metric.ball c r) (coefficientField (fun i => q i - v i)) :=
  weakNormalCoulomb_congr
    (weakNormalCoulomb_sub (coefficientField_memLp q) (coefficientField_memLp v) hq hv)
    (coefficientField_sub_ae q v).symm

end
end YangMillsUniqueness.Spatial.WeakCoulombSubtraction
