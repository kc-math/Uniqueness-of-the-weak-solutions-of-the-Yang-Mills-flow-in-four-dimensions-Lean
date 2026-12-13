import YangMillsUniqueness.Spatial.SmoothBallMultiplier
import YangMillsUniqueness.Spatial.CompactInteriorCutoff
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-! Smooth scalar multiplication at the critical exponent, and exact
identification of cutoff weak test values and gradients. Weak derivative
uniqueness retains the full product rule without discarding cutoff terms. -/

namespace YangMillsUniqueness.Spatial.SmoothBallCriticalMultiplier
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (b : Domain) (r : ℝ) (χ : Domain → ℝ) (hχ : Continuous χ)

def multiplyFour : Lp V 4 (domainMeasure (ball b r)) →L[ℝ] Lp V 4 (domainMeasure (ball b r)) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (domainMeasure (ball b r)) ∞ 4 4
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous b r hχ).toLp χ)

theorem multiplyFour_ae (q : Lp V 4 (domainMeasure (ball b r))) :
    multiplyFour b r χ hχ q =ᵐ[domainMeasure (ball b r)] fun x => χ x • q x := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).coeFn_holder (r := 4)
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous b r hχ).toLp χ) q
  change multiplyFour b r χ hχ q =ᵐ[domainMeasure (ball b r)] _ at h
  filter_upwards [h,(SmoothBallMultiplier.memLp_top_ball_of_continuous b r hχ).coeFn_toLp] with x hx hv
  simpa only [ContinuousLinearMap.lsmul_apply,hv] using hx

variable {b r} {K : Set Domain} (C : CompactInteriorCutoff.Data K (ball b r))

theorem multiplyTwo_eq (q : Lp V 2 (domainMeasure (ball b r)))
    (hs : ∀ᵐ x ∂domainMeasure (ball b r), x∉K → q x=0) :
    SmoothBallMultiplier.multiply b r C.value C.smooth.continuous q=q := by
  apply Lp.ext
  filter_upwards [SmoothBallMultiplier.multiply_ae b r C.value C.smooth.continuous q,hs] with x he hs
  rw [he]
  by_cases hx : x∈K
  · rw [C.one_on x hx,one_smul]
  · rw [hs hx,smul_zero]

theorem multiplyFour_eq (q : Lp V 4 (domainMeasure (ball b r)))
    (hs : ∀ᵐ x ∂domainMeasure (ball b r), x∉K → q x=0) :
    multiplyFour b r C.value C.smooth.continuous q=q := by
  apply Lp.ext
  filter_upwards [multiplyFour_ae b r C.value C.smooth.continuous q,hs] with x he hs
  rw [he]
  by_cases hx : x∈K
  · rw [C.one_on x hx,one_smul]
  · rw [hs hx,smul_zero]

variable {rank : ℕ}

theorem productGradient_eq (hr : 0<r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (hw : WeakGradient (ball b r) q D) (hs : ∀ᵐ x ∂domainMeasure (ball b r), x∉K → q x=0) :
    SmoothBallMultiplier.productGradient b r C.value (C.smooth.of_le (by simp)) q D=D := by
  have hp := SmoothBallMultiplier.weakGradient_product b hr C.value C.smooth q D hw
  rw [multiplyTwo_eq C q hs] at hp
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball q _ _ hp hw

end
end YangMillsUniqueness.Spatial.SmoothBallCriticalMultiplier
