import YangMillsUniqueness.Spatial.SmoothBallMultiplier
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-!
# Strong L1 closure and uniqueness of actual weak matrix gradients

Bounded scalar tests define continuous linear maps on L1. Consequently
strong L1 convergence of values and gradients preserves the complete
distributional identity. Gradient uniqueness follows from the actual
compact smooth test family and the fundamental lemma for distributions.
This supports products of two W1,2 fields without asserting L2 products.
-/

namespace YangMillsUniqueness.Spatial.WeakGradientL1

noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance finite_ball (c : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

def scalarTest (f : Domain → ℝ) (hf : MemLp f ∞ (domainMeasure (ball c r))) :
    Lp (MatrixFiber rank) 1 (domainMeasure (ball c r)) →L[ℝ] MatrixFiber rank :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (domainMeasure (ball c r)) ∞ 1 (hf.toLp f)

theorem scalarTest_integrable (f : Domain → ℝ) (hf : MemLp f ∞ (domainMeasure (ball c r)))
    (q : Lp (MatrixFiber rank) 1 (domainMeasure (ball c r))) :
    Integrable (fun x => f x • q x) (domainMeasure (ball c r)) :=
  memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1 hf (Lp.memLp q))

theorem scalarTest_apply (f : Domain → ℝ) (hf : MemLp f ∞ (domainMeasure (ball c r)))
    (q : Lp (MatrixFiber rank) 1 (domainMeasure (ball c r))) :
    scalarTest f hf q = ∫ x, f x • q x ∂domainMeasure (ball c r) := by
  rw [scalarTest, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx]

theorem weakGradient_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {q : ι → Lp (MatrixFiber rank) 1 (domainMeasure (ball c r))}
    {D : ι → Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r))}
    {q₀ : Lp (MatrixFiber rank) 1 (domainMeasure (ball c r))}
    {D₀ : Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r))}
    (hgrad : ∀ᶠ n in l, WeakGradient (ball c r) (q n) (D n))
    (hq : Tendsto q l (𝓝 q₀)) (hD : Tendsto D l (𝓝 D₀)) :
    WeakGradient (ball c r) q₀ D₀ := by
  intro φ hφ hs hu i
  have hm := SmoothBallMultiplier.memLp_top_ball_of_continuous c r hφ.continuous
  have hdm : MemLp (fun x => testDerivative φ x i) ∞ (domainMeasure (ball c r)) :=
    SmoothBallMultiplier.memLp_top_ball_of_continuous c r
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  let P := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL 1
    (domainMeasure (ball c r))
  have hP (v : Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r))) :
      P v =ᵐ[domainMeasure (ball c r)] fun x => v x i :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL v
  let J := scalarTest (rank := rank) (fun x => testDerivative φ x i) hdm
  let L := (scalarTest φ hm).comp P
  have hJ (v : Lp (MatrixFiber rank) 1 (domainMeasure (ball c r))) :
      J v = ∫ x, testDerivative φ x i • v x ∂domainMeasure (ball c r) := scalarTest_apply _ _ v
  have hL (v : Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r))) :
      L v = ∫ x, φ x • v x i ∂domainMeasure (ball c r) := by
    rw [show L v = scalarTest φ hm (P v) from rfl, scalarTest_apply]
    apply integral_congr_ae
    filter_upwards [hP v] with x hx
    rw [hx]
  have heq : (fun n => J (q n)) =ᶠ[l] fun n => -L (D n) := by
    filter_upwards [hgrad] with n hn
    rw [hJ, hL]
    exact (hn φ hφ hs hu i).2.2
  have hid : J q₀ = -L D₀ := tendsto_nhds_unique
    (J.continuous.tendsto _ |>.comp hq)
    (((L.continuous.tendsto _ |>.comp hD).neg).congr' heq.symm)
  refine ⟨scalarTest_integrable _ hdm q₀, ?_, ?_⟩
  · exact (scalarTest_integrable φ hm (P D₀)).congr
      ((hP D₀).mono fun _ hx => congrArg (φ _ • ·) hx)
  · rw [← hJ, ← hL]
    exact hid

/-- Uniqueness is proved at L1, rather than upgrading an L1 product to
an unproved L2 weak derivative. -/
theorem weakGradient_unique
    (q : Lp (MatrixFiber rank) 1 (domainMeasure (ball c r)))
    (D D' : Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) q D) (hD' : WeakGradient (ball c r) q D') : D = D' := by
  have hi (i : Fin 4) : ∀ᵐ x ∂domainMeasure (ball c r), D x i = D' x i := by
    have hDi : Integrable (fun x => D x i) (domainMeasure (ball c r)) :=
      memLp_one_iff_integrable.mp ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp'
        (Lp.memLp D))
    have hDi' : Integrable (fun x => D' x i) (domainMeasure (ball c r)) :=
      memLp_one_iff_integrable.mp ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp'
        (Lp.memLp D'))
    have hz : ∀ᵐ x ∂domainMeasure (ball c r), x ∈ ball c r → D x i - D' x i = 0 := by
      apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hDi.sub hDi').locallyIntegrable.locallyIntegrableOn (ball c r))
      intro φ hφ hs hu
      have h₁ := hD φ hφ hs hu i
      have h₂ := hD' φ hφ hs hu i
      have he : (∫ x, φ x • D x i ∂domainMeasure (ball c r)) =
          ∫ x, φ x • D' x i ∂domainMeasure (ball c r) :=
        neg_injective (h₁.2.2.symm.trans h₂.2.2)
      change (∫ x, φ x • (D x i - D' x i) ∂domainMeasure (ball c r)) = 0
      simp_rw [smul_sub]
      rw [integral_sub h₁.2.1 h₂.2.1, he, sub_self]
    filter_upwards [hz, self_mem_ae_restrict isOpen_ball.measurableSet] with x hx hxu
    exact sub_eq_zero.mp (hx hxu)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact PiLp.ext hx

end
end YangMillsUniqueness.Spatial.WeakGradientL1
