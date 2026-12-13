import YangMillsUniqueness.Spatial.NeumannBoundaryData
import YangMillsUniqueness.Spatial.SobolevTraceTransport
import YangMillsUniqueness.Spatial.ClosedGroupNeumann

/-!
# Lie preservation for the actual inverse with boundary forcing

Orthogonal fibre projection commutes with the canonical boundary trace
and the true weak differential form. For Lie-valued coefficients,
interior forcing and boundary forcing, uniqueness therefore puts the
same constructed inverse in the Lie algebra, including its gradient
and its actual boundary trace. The group is any closed orthogonal matrix
group; connectedness and irreducibility are not assumed.
-/

namespace YangMillsUniqueness.Spatial.LieNeumannBoundaryInverse

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open SobolevTraceLinear SobolevTraceTransport WeakBallTrace Geometry.BallTraceEstimate
open ProjectedWeakNeumann NeumannBoundaryData
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem inner_projected_test {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Submodule ℝ (MatrixFiber rank)) (f v : Lp (MatrixFiber rank) 2 μ)
    (hf : ∀ᵐ x ∂μ, f x ∈ L) :
    inner ℝ f (L.starProjection.compLpL 2 μ v) = inner ℝ f v := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L.starProjection.coeFn_compLpL v, hf] with x hx hfx
  rw [hx, ← L.inner_starProjection_left_eq_right, L.starProjection_eq_self_iff.mpr hfx]

variable {c : Domain} {r : ℝ}

theorem meanLoad_projection (hr : 0 < r) (L : Submodule ℝ (MatrixFiber rank))
    (d : Data rank c r) (hf : ∀ᵐ x ∂domainMeasure (ball c r), d.1 x ∈ L)
    (hg : ∀ᵐ θ ∂sphereMeasure, d.2 θ ∈ L) (w : MeanZeroSpace (rank := rank) (ball c r)) :
    meanLoad hr d (mapGraph (ball c r) L.starProjection w) = meanLoad hr d w := by
  rw [meanLoad_apply, meanLoad_apply, meanTraceL_mapGraph]
  change inner ℝ d.1 (L.starProjection.compLpL 2 (domainMeasure (ball c r)) (value (ball c r) w)) +
    r^3*inner ℝ d.2 (L.starProjection.compLpL 2 sphereMeasure (meanTraceL hr w)) = _
  rw [inner_projected_test _ L _ _ hf, inner_projected_test _ L _ _ hg]

theorem inverse_mem (hr : 0 < r) (L : Submodule ℝ (MatrixFiber rank))
    (hcomm : ∀ a ∈ L, ∀ v, L.starProjection ⁅a, v⁆ = ⁅a, L.starProjection v⁆)
    {P C : ℝ} (hP : MeanZeroPoincare (rank := rank) (ball c r) P) (hP₀ : 0 ≤ P)
    (hS : StrongCriticalBound (rank := rank) (ball c r) C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (hsmall : 2*C*‖a‖ < 1)
    (ha : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, a x i ∈ L)
    (d : Data rank c r) (hf : ∀ᵐ x ∂domainMeasure (ball c r), d.1 x ∈ L)
    (hg : ∀ᵐ θ ∂sphereMeasure, d.2 θ ∈ L) :
    let u := NeumannBoundaryData.inverse hP hP₀ hS hC hr a hsmall d
    (∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ L) ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i, gradient (ball c r) u x i ∈ L) ∧
      (∀ᵐ θ ∂sphereMeasure, meanTraceL hr u θ ∈ L) := by
  intro u
  have hspec (w : MeanZeroSpace (rank := rank) (ball c r)) :
      form (ball c r) hS hC a u w = meanLoad hr d w :=
    NeumannFunctionalInverse.inverse_spec (ball c r) hP hP₀ hS hC a hsmall _ w
  have he : mapGraph (ball c r) L.starProjection u = u := by
    apply NeumannFunctionalInverse.inverse_unique (ball c r) hP hP₀ hS hC a hsmall (meanLoad hr d)
    intro w
    rw [form_mapGraph_left (ball c r) L hcomm hS hC a ha, hspec, meanLoad_projection hr L d hf hg]
  refine ⟨?_, ?_, ?_⟩
  · have hv := value_mapGraph_ae (ball c r) L.starProjection u
    rw [he] at hv
    filter_upwards [hv] with x hx
    rw [hx]
    exact L.starProjection_apply_mem _
  · have hd := gradient_mapGraph_ae (ball c r) L.starProjection u
    rw [he] at hd
    filter_upwards [hd] with x hx
    intro i
    rw [hx, mapCoefficients_apply]
    exact L.starProjection_apply_mem _
  · have ht := meanTraceL_mapGraph hr L.starProjection u
    rw [he] at ht
    have hta := L.starProjection.coeFn_compLpL (meanTraceL hr u)
    rw [← ht] at hta
    filter_upwards [hta] with θ hθ
    rw [hθ]
    exact L.starProjection_apply_mem _

theorem ballInverse_lie (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hsmall : 34*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖ < 1)
    (ha : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, a x i ∈ G.lie)
    (d : Data rank c r) (hf : ∀ᵐ x ∂domainMeasure (ball c r), d.1 x ∈ G.lie)
    (hg : ∀ᵐ θ ∂sphereMeasure, d.2 θ ∈ G.lie) :
    let u := ballInverse hr a hsmall d
    (∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i, gradient (ball c r) u x i ∈ G.lie) ∧
      (∀ᵐ θ ∂sphereMeasure, meanTraceL hr u θ ∈ G.lie) :=
  inverse_mem hr G.lie
    (fun a ha v => SkewLieProjection.starProjection_commutator G.lie
      (fun _ hX _ hY => G.bracket_mem hX hY) (fun _ hX => G.lie_skew hX) ha v)
    (WeakBallPoincare.meanZeroPoincare_ball c hr) (by positivity)
    (SmoothBallSobolev.strongCriticalBound_ball rank c hr) (by positivity) a (by nlinarith [hsmall]) ha d hf hg

end
end YangMillsUniqueness.Spatial.LieNeumannBoundaryInverse
