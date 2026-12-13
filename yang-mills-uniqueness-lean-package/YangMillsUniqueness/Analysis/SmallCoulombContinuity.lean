import YangMillsUniqueness.Spatial.SmallCoulombBall

/-!
# Strong connection convergence from actual curvature convergence

The static nonlinear difference estimate supplies a genuine strong limit
of values, full weak derivatives and critical L4 representatives. The
chosen small normal Coulomb representatives and their curvature limit
are explicit inputs; no gauge existence is inferred from this result.
-/

namespace YangMillsUniqueness.SmallCoulombContinuity

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WithLp
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature CoulombBallSobolev SmallCoulombBall
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

/-- Actual value and weak derivative classes in the Hilbert graph norm. -/
def graphState {c : Domain} {r : ℝ} (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r) :
    WithLp 2 (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) ×
      Lp (TensorFiber rank) 2 (domainMeasure (ball c r))) := toLp 2 (valueTwo q, gradientTensor D)

/-- Curvature convergence in L2 forces strong convergence in the actual
H1 graph and critical L4 norms on a uniformly small normal Coulomb branch.
This applies to arbitrary filters, including a one-sided initial trace. -/
theorem tendsto_of_curvature_tendsto {ι : Type*} {l : Filter ι}
    (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : ι → Values (rank := rank) c r) (D : ι → Gradients (rank := rank) c r)
    (q₀ : Values (rank := rank) c r) (D₀ : Gradients (rank := rank) c r)
    (hq : ∀ t i, WeakGradient (ball c r) (q t i) (D t i))
    (h₀ : ∀ i, WeakGradient (ball c r) (q₀ i) (D₀ i))
    (hC : ∀ t, WeakNormalCoulomb (ball c r) (coefficientField (q t)))
    (hC₀ : WeakNormalCoulomb (ball c r) (coefficientField q₀))
    (a : ι → Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (a₀ : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (ha : ∀ t, a t =ᵐ[domainMeasure (ball c r)] coefficientField (q t))
    (ha₀ : a₀ =ᵐ[domainMeasure (ball c r)] coefficientField q₀)
    (hsmall : ∀ᶠ t in l, 4*criticalConstant*(‖a t‖+‖a₀‖) ≤ 1)
    (hF : Tendsto (fun t => curvature (a t) (D t)) l (𝓝 (curvature a₀ D₀))) :
    Tendsto (fun t => valueTwo (q t)) l (𝓝 (valueTwo q₀)) ∧
    Tendsto (fun t => gradientTensor (D t)) l (𝓝 (gradientTensor D₀)) ∧
    Tendsto a l (𝓝 a₀) ∧ Tendsto (fun t => graphState (q t) (D t)) l (𝓝 (graphState q₀ D₀)) := by
  have hFnorm : Tendsto (fun t => ‖curvature (a t) (D t)-curvature a₀ D₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hF
  have hb := hsmall.mono fun t ht =>
    difference_bounds c hr (q t) q₀ (D t) D₀ (hq t) h₀ (hC t) hC₀ (a t) a₀ (ha t) ha₀ ht
  have hVnorm : Tendsto (fun t => ‖valueTwo (q t)-valueTwo q₀‖) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun _ ht => ht.2.1)
    simpa only [mul_zero] using hFnorm.const_mul (16*r)
  have hGnorm : Tendsto (fun t => ‖gradientTensor (D t)-gradientTensor D₀‖) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun _ ht => ht.1)
    simpa only [mul_zero] using hFnorm.const_mul 2
  have hAnorm : Tendsto (fun t => ‖a t-a₀‖) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun _ ht => ht.2.2)
    simpa only [mul_zero] using hFnorm.const_mul (2*criticalConstant)
  have hV := tendsto_iff_norm_sub_tendsto_zero.mpr hVnorm
  have hG := tendsto_iff_norm_sub_tendsto_zero.mpr hGnorm
  refine ⟨hV, hG, tendsto_iff_norm_sub_tendsto_zero.mpr hAnorm, ?_⟩
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp
    (hV.prodMk_nhds hG)

end
end YangMillsUniqueness.SmallCoulombContinuity
