import YangMillsUniqueness.Spatial.BallRellich
import YangMillsUniqueness.Analysis.DiscreteTemporalRegularity

/-!
# Spatially justified temporal compactness for the actual gauge paths

Uniform pointwise bounds and actual weak spatial gradient bounds on all
partition nodes now supply their compact L2 closure by the proved ball
Rellich theorem. Thus the temporal construction no longer assumes any
compact set of nodes. For a compact target, even the pointwise node
bound is derived directly from membership in that target. Its same continuous group-valued limit and same
constructed L2 velocity retain the physical energy bound, nontrivial weak
limit filter, Bochner primitive equation, literal scalar-test time
identity, and absolute continuity on the closed time interval.

The discrete nodes, their spatial bounds, their common initial value,
and their static stability estimate remain inputs. This result does not
construct Uhlenbeck gauges or assert a spatial gauge equation for the limit.
-/

namespace YangMillsUniqueness.SpatialTemporalGaugeLimit
noncomputable section
open Set Filter MeasureTheory Geometry Metric
open Spatial Spatial.WeakCoulombAlignment DiscreteTemporalRegularity
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2

/-- Exactly the partition nodes that occur in the discrete construction. -/
def nodeSet {H : Type*} (S : ℕ → ℕ → H) (N : ℕ → ℕ) : Set H :=
  {q | ∃ m j, j ≤ N m ∧ q = S m j}

theorem node_mem_closure {H : Type*} [TopologicalSpace H]
    (S : ℕ → ℕ → H) (N : ℕ → ℕ) (m j : ℕ) (hj : j ≤ N m) :
    S m j ∈ closure (nodeSet S N) :=
  subset_closure ⟨m, j, hj, rfl⟩

/-- Actual ball Rellich compactness constructs a compact set containing
all partition nodes from their spatial bounds. -/
theorem isCompact_nodeClosure {rank : ℕ}
    (x₀ : Domain) {R K M : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
    (N : ℕ → ℕ)
    (hbound : ∀ m j, j ≤ N m →
      ∀ᵐ x ∂domainMeasure (ball x₀ R), ‖S m j x‖ ≤ K)
    (hgrad : ∀ m j, j ≤ N m →
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
        WeakGradient (ball x₀ R) (S m j) D ∧ ‖D‖ ≤ M) :
    IsCompact (closure (nodeSet S N)) := by
  apply Spatial.BallRellich.isCompact_closure_of_uniform_bounds x₀ hR hK (nodeSet S N)
  · rintro q ⟨m, j, hj, rfl⟩
    exact hbound m j hj
  · rintro q ⟨m, j, hj, rfl⟩
    exact hgrad m j hj

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The complete temporal conclusion now follows from actual spatial
bounds of the nodes, with no abstract compact-node-set hypothesis. -/
theorem exists_group_valued_path_with_temporal_regularity
    (x₀ : Domain) {R K M : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
    (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j + 1) - A m j = ∫ u in time m j..time m (j + 1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j + 1) - S m j‖ ≤ C * ‖A m (j + 1) - A m j‖)
    (hnodebound : ∀ m j, j ≤ N m →
      ∀ᵐ x ∂domainMeasure (ball x₀ R), ‖S m j x‖ ≤ K)
    (hnodegrad : ∀ m j, j ≤ N m →
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
        WeakGradient (ball x₀ R) (S m j) D ∧ ‖D‖ ≤ M)
    {G : Set (MatrixFiber rank)} (hG : IsClosed G)
    (hnodeG : ∀ m j, j ≤ N m → ∀ᵐ x ∂(domainMeasure (ball x₀ R)), S m j x ∈ G)
    (mesh : ℕ → ℝ)
    (hmesh : ∀ m j, j < N m → time m (j + 1) - time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0))
    (S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) (hinitial : ∀ m, S m 0 = S₀) :
    ∃ f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))), ∃ φ : ℕ → ℕ,
      ∃ v : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) 2 (volume : Measure ℝ),
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂(domainMeasure (ball x₀ R)), f t x ∈ G) ∧
      ‖v‖ ^ 2 ≤ C ^ 2 * (∫ u in 0..T, ‖F u‖ ^ 2) ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
        (∀ z : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) 2 (volume : Measure ℝ), Tendsto
          (fun m => inner ℝ
            (DiscreteVelocityLimit.velocityLp (time (φ m)) (S (φ m)) (N (φ m))) z)
          l (𝓝 (inner ℝ v z))) ∧
        (∀ t : Icc (0 : ℝ) T, f t - S₀ = ∫ u in 0..(t : ℝ), v u) ∧
        extendPath f S₀ 0 = S₀ ∧
        ContinuousOn (extendPath f S₀) (Icc 0 T) ∧
        MemLp (fun t => v t) 2 (volume.restrict (Icc 0 T)) ∧
        Model.HasWeakTimeDerivative (extendPath f S₀) v T ∧
        PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (extendPath f S₀) 0 T := by
  exact DiscreteTemporalRegularity.exists_group_valued_path_with_temporal_regularity
    (domainMeasure (ball x₀ R)) hT hC time S A N htime hstart hfinish F hF hinc hstability
    (isCompact_nodeClosure x₀ hR hK S N hnodebound hnodegrad)
    (fun m j hj => node_mem_closure S N m j hj) hG hnodeG
    mesh hmesh hmeshlim S₀ hinitial

/-- For a compact target such as the paper's structure group, the uniform
pointwise node bound is itself a consequence of target membership. Thus no
pointwise bound constant or compact node set is supplied to this full
spatial-and-temporal construction. -/
theorem exists_compact_target_path_with_temporal_regularity
    (x₀ : Domain) {R M : ℝ} (hR : 0 < R)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
    (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j + 1) - A m j = ∫ u in time m j..time m (j + 1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j + 1) - S m j‖ ≤ C * ‖A m (j + 1) - A m j‖)
    (hnodegrad : ∀ m j, j ≤ N m →
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
        WeakGradient (ball x₀ R) (S m j) D ∧ ‖D‖ ≤ M)
    {G : Set (MatrixFiber rank)} (hG : IsCompact G)
    (hnodeG : ∀ m j, j ≤ N m → ∀ᵐ x ∂(domainMeasure (ball x₀ R)), S m j x ∈ G)
    (mesh : ℕ → ℝ)
    (hmesh : ∀ m j, j < N m → time m (j + 1) - time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0))
    (S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) (hinitial : ∀ m, S m 0 = S₀) :
    ∃ f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))), ∃ φ : ℕ → ℕ,
      ∃ v : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) 2 (volume : Measure ℝ),
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂(domainMeasure (ball x₀ R)), f t x ∈ G) ∧
      ‖v‖ ^ 2 ≤ C ^ 2 * (∫ u in 0..T, ‖F u‖ ^ 2) ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
        (∀ z : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) 2 (volume : Measure ℝ), Tendsto
          (fun m => inner ℝ
            (DiscreteVelocityLimit.velocityLp (time (φ m)) (S (φ m)) (N (φ m))) z)
          l (𝓝 (inner ℝ v z))) ∧
        (∀ t : Icc (0 : ℝ) T, f t - S₀ = ∫ u in 0..(t : ℝ), v u) ∧
        extendPath f S₀ 0 = S₀ ∧
        ContinuousOn (extendPath f S₀) (Icc 0 T) ∧
        MemLp (fun t => v t) 2 (volume.restrict (Icc 0 T)) ∧
        Model.HasWeakTimeDerivative (extendPath f S₀) v T ∧
        PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (extendPath f S₀) 0 T := by
  obtain ⟨K, hK, hbound⟩ := hG.isBounded.exists_pos_norm_le
  exact exists_group_valued_path_with_temporal_regularity x₀ hR hK.le hT hC
    time S A N htime hstart hfinish F hF hinc hstability
    (fun m j hj => (hnodeG m j hj).mono (fun x hx => hbound (S m j x) hx))
    hnodegrad hG.isClosed hnodeG mesh hmesh hmeshlim S₀ hinitial

end
end YangMillsUniqueness.SpatialTemporalGaugeLimit
