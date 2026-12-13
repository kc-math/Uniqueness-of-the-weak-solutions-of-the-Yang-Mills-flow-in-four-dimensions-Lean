import YangMillsUniqueness.Analysis.ConstructedCoulombTemporal
import YangMillsUniqueness.Spatial.NormalizedGaugeStability

/-!
# The temporal Coulomb construction from normalized small nodes

The node increment estimate is proved from the actual minimizing
rotations and the small normal Coulomb equations. The entry theorem
therefore needs no assumed increment stability, no selected limiting
path, and no limiting temporal identity. Existence and curvature
covariance of the chosen small nodes remain explicit static inputs.
-/

namespace YangMillsUniqueness.NormalizedCoulombConstruction

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment DiscreteRelativeGenerator SmallCoulombClosure CoulombBallSobolev HilbertCurvature
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank}
local notation "μₓ" => domainMeasure (ball c r)

structure Data (G : ClosedMatrixGroup rank) (c : Domain) (r T ρ : ℝ) (hT : 0 < T)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
    (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
    (S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) where
  time : ℕ → ℕ → ℝ
  node : ℕ → ℕ → Node G c r
  count : ℕ → ℕ
  strict : ∀ m, StrictMono (time m)
  start : ∀ m, time m 0 = 0
  finish : ∀ m, time m (count m) = T
  mesh : ℕ → ℝ
  mesh_bound : ∀ m j, j < count m → time m (j+1)-time m j ≤ mesh m
  mesh_zero : Tendsto mesh atTop (𝓝 0)
  physical : ∀ m j, j ≤ count m → (node m j).physical =
    ContinuousTimeLpTest.clamped hT.le A (time m j)
  curvature : ∀ m j, j ≤ count m → (node m j).connection.curvature =
    Gauge.TensorCurvatureTransfer.conjugate (node m j).gauge.val
      (ContinuousTimeLpTest.clamped hT.le F (time m j)) (node m j).orthogonal.property
  small : ∀ m j, j ≤ count m → ‖(node m j).connection.four‖ ≤ ρ
  minimizing : ∀ m j, j < count m → ∀ b ∈ G.carrier,
    (∫ x, ‖MatrixFiber.transpose ((node m j).gauge.val x)*(node m (j+1)).gauge.val x-1‖^2
      ∂domainMeasure (ball c r)) ≤
    ∫ x, ‖MatrixFiber.transpose ((node m j).gauge.val x)*(node m (j+1)).gauge.val x-b‖^2
      ∂domainMeasure (ball c r)
  initial : ∀ m, (node m 0).gauge.val = S₀

def Data.withStability (hr : 0 < r) (hT : 0 < T)
    (hρ : 8*criticalConstant*ρ ≤ 1)
    {A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 μₓ)}
    {F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 μₓ)}
    {S₀ : Lp (MatrixFiber rank) 2 μₓ}
    (B : Data G c r T ρ hT A F S₀) :
    ConstructedCoulombTemporal.Data G c r T ρ (32*r) hT A F S₀ where
  time := B.time
  node := B.node
  count := B.count
  strict := B.strict
  start := B.start
  finish := B.finish
  mesh := B.mesh
  mesh_bound := B.mesh_bound
  mesh_zero := B.mesh_zero
  physical := B.physical
  curvature := B.curvature
  small := B.small
  stability := by
    intro m j hj
    exact NormalizedGaugeStability.node_norm_sub_le_of_bound hr G (B.node m j) (B.node m (j+1))
      hρ (B.small m j hj.le) (B.small m (j+1) (Nat.succ_le_of_lt hj)) (B.minimizing m j hj)
  minimizing := B.minimizing
  initial := B.initial

/-- Full temporal regularity and its quantitative estimates are conclusions
from actual normalized small nodes and the physical Bochner primitive. -/
theorem nonempty_output (hr : 0 < r) (hT : 0 < T)
    (hρ : 8*criticalConstant*ρ ≤ 1)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 μₓ))
    (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 μₓ))
    (hALie : ∀ t, ∀ᵐ x ∂μₓ, ∀ i, A t x i ∈ G.lie)
    (S₀ : Lp (MatrixFiber rank) 2 μₓ)
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hW : ∀ t : Icc (0 : ℝ) T, A t-A ⟨0, le_rfl, hT.le⟩ = ∫ u in 0..(t : ℝ), W u)
    (B : Data G c r T ρ hT A F S₀) :
    Nonempty (ConstructedCoulombTemporal.Output G c r T ρ hT A F S₀ W) :=
  ConstructedCoulombTemporal.nonempty_output hr hT (by positivity) hρ A F hALie S₀ W hW
    (B.withStability hr hT hρ)

end
end YangMillsUniqueness.NormalizedCoulombConstruction
