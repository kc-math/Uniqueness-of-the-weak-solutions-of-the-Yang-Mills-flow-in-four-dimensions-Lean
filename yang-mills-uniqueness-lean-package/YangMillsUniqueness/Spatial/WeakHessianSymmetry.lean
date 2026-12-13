import YangMillsUniqueness.Spatial.WeakPoissonCalculus
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
import YangMillsUniqueness.Geometry.WeakNormalBallHodge

/-!
# Mixed symmetry of genuine weak Hessians

The actual weak first derivative has zero distributional curl. Testing
its actual weak second derivatives against compact smooth potentials
therefore gives equality of the mixed coefficients. The distributional
fundamental lemma identifies their L2 classes on an open finite-volume
domain. No classical derivative of the original field is presumed.
-/

namespace YangMillsUniqueness.Spatial.WeakHessianSymmetry
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem mixed_ae (hU : IsOpen U) {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hw : WeakGradient U q D) (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hH : ∀ j, WeakGradient U (fun x => D x j) (H j)) (i j : Fin 4) :
    (fun x => H j x i) =ᵐ[domainMeasure U] fun x => H i x j := by
  have hi : Integrable (fun x => H j x i) (domainMeasure U) :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp (H j))).integrable (by norm_num)
  have hj : Integrable (fun x => H i x j) (domainMeasure U) :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).comp_memLp' (Lp.memLp (H i))).integrable (by norm_num)
  have hz : ∀ᵐ x ∂domainMeasure U, x ∈ U → H j x i - H i x j = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hi.sub hj).locallyIntegrable.locallyIntegrableOn U)
    intro φ hφ hs hu
    have h₁ := hH j φ hφ hs hu i
    have h₂ := hH i φ hφ hs hu j
    have hc := ((WeakPoissonCalculus.weakCurl_gradient hw) φ hφ hs hu i j).2.2.2
    simp only [PiLp.zero_apply, smul_zero, integral_zero, neg_zero] at hc
    have he : (∫ x, φ x • H j x i ∂domainMeasure U) = ∫ x, φ x • H i x j ∂domainMeasure U :=
      neg_injective (h₁.2.2.symm.trans ((sub_eq_zero.mp hc).trans h₂.2.2))
    change (∫ x, φ x • (H j x i-H i x j) ∂domainMeasure U) = 0
    simp_rw [smul_sub]
    rw [integral_sub h₁.2.1 h₂.2.1, he, sub_self]
  filter_upwards [hz,self_mem_ae_restrict hU.measurableSet] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

theorem mixed_projection_eq (hU : IsOpen U) {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hw : WeakGradient U q D) (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hH : ∀ j, WeakGradient U (fun x => D x j) (H j)) (i j : Fin 4) :
    coefficientProjection U i (H j) = coefficientProjection U j (H i) :=
  Lp.ext ((coefficientProjection_ae U i (H j)).trans
    ((mixed_ae hU hw H hH i j).trans (coefficientProjection_ae U j (H i)).symm))

local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem curlCoefficient_eq_zero (c : Domain) (r : ℝ) {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hw : WeakGradient (ball c r) q D)
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hH : ∀ j, WeakGradient (ball c r) (fun x => D x j) (H j)) (i j : Fin 4) :
    WeakNormalBallHodge.curlCoefficient H i j = 0 := by
  rw [WeakNormalBallHodge.curlCoefficient, mixed_projection_eq isOpen_ball hw H hH i j, sub_self]

theorem curlEnergy_eq_zero (c : Domain) (r : ℝ) {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hw : WeakGradient (ball c r) q D)
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hH : ∀ j, WeakGradient (ball c r) (fun x => D x j) (H j)) :
    WeakNormalBallHodge.curlEnergy H = 0 := by
  simp only [WeakNormalBallHodge.curlEnergy, curlCoefficient_eq_zero c r hw H hH,
    norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero]

end
end YangMillsUniqueness.Spatial.WeakHessianSymmetry
