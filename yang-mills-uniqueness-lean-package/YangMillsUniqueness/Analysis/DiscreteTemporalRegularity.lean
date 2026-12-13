import YangMillsUniqueness.Analysis.DiscreteVelocityLimit
import YangMillsUniqueness.Analysis.PrimitiveWeakDerivative

/-!
# Literal temporal regularity of the constructed discrete gauge limit

The continuous path on the closed time interval is extended by its
prescribed initial field outside that interval. The same constructed L2
velocity satisfies the actual scalar-test weak derivative and the full
finite-disjoint-interval absolute-continuity condition on the interval.
The extracted subsequence, group constraint, physical energy bound, and
nontrivial weak-limit filter are all retained.

Only continuity on the closed interval is claimed for this extension.
Spatial Rellich compactness and the discrete static stability estimate
remain explicit inputs. No spatial gauge equation, curvature identity,
or `Model.StruweTemporalSolution` is asserted here.
-/

namespace YangMillsUniqueness.DiscreteTemporalRegularity
noncomputable section
open Set Filter MeasureTheory Geometry
open scoped Topology ENNReal

section Extension
variable {H : Type*} [TopologicalSpace H] {T : ℝ}

/-- Preserve the subtype path at both endpoints, using the initial field
only outside the entire closed interval. -/
def extendPath (f : C(Icc (0 : ℝ) T, H)) (S₀ : H) : ℝ → H :=
  fun t => if ht : t ∈ Icc 0 T then f ⟨t, ht⟩ else S₀

@[simp] theorem extendPath_of_mem (f : C(Icc (0 : ℝ) T, H)) (S₀ : H)
    (t : ℝ) (ht : t ∈ Icc 0 T) : extendPath f S₀ t = f ⟨t, ht⟩ := by
  simp only [extendPath, dite_eq_left ht]

@[simp] theorem extendPath_of_notMem (f : C(Icc (0 : ℝ) T, H)) (S₀ : H)
    (t : ℝ) (ht : t ∉ Icc 0 T) : extendPath f S₀ t = S₀ := by
  simp only [extendPath, dite_eq_right ht]

@[simp] theorem extendPath_subtype (f : C(Icc (0 : ℝ) T, H)) (S₀ : H)
    (t : Icc (0 : ℝ) T) : extendPath f S₀ t = f t :=
  extendPath_of_mem f S₀ t t.property

end Extension

section Primitive
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A primitive identity for a continuous subtype path gives the literal
temporal regularity of its real-time extension and the initial trace. -/
theorem temporal_regularity_of_subtype_primitive {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, H)) (S₀ : H) (v : Lp H 2 (volume : Measure ℝ))
    (hprimitive : ∀ t : Icc (0 : ℝ) T, f t - S₀ = ∫ u in 0..(t : ℝ), v u) :
    extendPath f S₀ 0 = S₀ ∧
      ContinuousOn (extendPath f S₀) (Icc 0 T) ∧
      MemLp (fun t => v t) 2 (volume.restrict (Icc 0 T)) ∧
      Model.HasWeakTimeDerivative (extendPath f S₀) v T ∧
      PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (extendPath f S₀) 0 T := by
  have hrep : ∀ t ∈ Icc 0 T, extendPath f S₀ t - S₀ = ∫ u in 0..t, v u := by
    intro t ht
    simpa only [extendPath_of_mem f S₀ t ht] using hprimitive ⟨t, ht⟩
  refine ⟨?_, PrimitiveWeakDerivative.temporal_regularity_of_primitive hT v hrep⟩
  have hzero := hrep 0 ⟨le_rfl, hT⟩
  simpa only [intervalIntegral.integral_same, sub_eq_zero] using hzero

end Primitive

section Discrete
variable {X V : Type*} [MeasurableSpace X] (μ : Measure X) {rank : ℕ}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The actual discrete construction produces a group-valued continuous
L2 limit with its literal weak time derivative and absolute continuity.
The same velocity is retained as the weak limit of the same extracted
step velocities, with the proved physical energy bound. -/
theorem exists_group_valued_path_with_temporal_regularity
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 μ)
    (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j + 1) - A m j = ∫ u in time m j..time m (j + 1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j + 1) - S m j‖ ≤ C * ‖A m (j + 1) - A m j‖)
    {K : Set (Lp (MatrixFiber rank) 2 μ)} (hK : IsCompact K)
    (hnodeK : ∀ m j, j ≤ N m → S m j ∈ K)
    {G : Set (MatrixFiber rank)} (hG : IsClosed G)
    (hnodeG : ∀ m j, j ≤ N m → ∀ᵐ x ∂μ, S m j x ∈ G)
    (mesh : ℕ → ℝ)
    (hmesh : ∀ m j, j < N m → time m (j + 1) - time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0))
    (S₀ : Lp (MatrixFiber rank) 2 μ) (hinitial : ∀ m, S m 0 = S₀) :
    ∃ f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μ), ∃ φ : ℕ → ℕ,
      ∃ v : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ),
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂μ, f t x ∈ G) ∧
      ‖v‖ ^ 2 ≤ C ^ 2 * (∫ u in 0..T, ‖F u‖ ^ 2) ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
        (∀ z : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ), Tendsto
          (fun m => inner ℝ
            (DiscreteVelocityLimit.velocityLp (time (φ m)) (S (φ m)) (N (φ m))) z)
          l (𝓝 (inner ℝ v z))) ∧
        (∀ t : Icc (0 : ℝ) T, f t - S₀ = ∫ u in 0..(t : ℝ), v u) ∧
        extendPath f S₀ 0 = S₀ ∧
        ContinuousOn (extendPath f S₀) (Icc 0 T) ∧
        MemLp (fun t => v t) 2 (volume.restrict (Icc 0 T)) ∧
        Model.HasWeakTimeDerivative (extendPath f S₀) v T ∧
        PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (extendPath f S₀) 0 T := by
  obtain ⟨f, φ, v, hφ, hlim, hf0, hfG, hv, l, hl, hle, hweak, hrep⟩ :=
    DiscreteVelocityLimit.exists_group_valued_path_and_weak_velocity μ hT hC
      time S A N htime hstart hfinish F hF hinc hstability hK hnodeK hG hnodeG
      mesh hmesh hmeshlim S₀ hinitial
  exact ⟨f, φ, v, hφ, hlim, hf0, hfG, hv, l, hl, hle, hweak, hrep,
    temporal_regularity_of_subtype_primitive hT.le f S₀ v hrep⟩

end Discrete
end
end YangMillsUniqueness.DiscreteTemporalRegularity
