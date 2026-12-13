import YangMillsUniqueness.Spatial.WeakGradientLimit
import YangMillsUniqueness.Analysis.SpatialTemporalGaugeLimit
import YangMillsUniqueness.Analysis.SpatialGradientMeasurability
import Mathlib.Analysis.Convex.Basic

/-!
# Spatial derivative bounds along the constructed temporal limit

The set of actual L2 weak Sobolev fields with a fixed gradient bound is
convex and strongly closed. Thus affine interpolation and its uniform
limit preserve that same bound, although the interpolants need not be
group-valued. Every time of the constructed group-valued limit, including
both endpoints, has an actual weak spatial gradient with that bound.

For open spatial domains, uniqueness of the weak derivative and the
measurable embedding of its closed graph also give a strongly measurable
spatial gradient with actual L-infinity time membership. No nonlinear
spatial gauge equation is asserted by this module.
-/

namespace YangMillsUniqueness.SpatialGradientPath
noncomputable section
open Set Filter MeasureTheory Geometry Metric WithLp
open Spatial Spatial.WeakCoulombAlignment Spatial.WeakSobolevClosed
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The bound on the actual weak spatial derivative is convex. -/
theorem convex_gradientBoundedSet (M : ℝ) :
    Convex ℝ {q : Lp (MatrixFiber rank) 2 (domainMeasure U) |
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        WeakGradient U q D ∧ ‖D‖ ≤ M} := by
  intro q₁ h₁ q₂ h₂ a b ha hb hab
  obtain ⟨D₁, hw₁, hD₁⟩ := h₁
  obtain ⟨D₂, hw₂, hD₂⟩ := h₂
  refine ⟨a • D₁ + b • D₂, ?_, ?_⟩
  · have hz₁ : (toLp 2 (q₁, D₁) : Ambient (rank := rank) U) ∈ weakGraph U :=
      (mem_weakGraph_iff U _).mpr hw₁
    have hz₂ : (toLp 2 (q₂, D₂) : Ambient (rank := rank) U) ∈ weakGraph U :=
      (mem_weakGraph_iff U _).mpr hw₂
    have hz : a • (toLp 2 (q₁, D₁) : Ambient (rank := rank) U) +
        b • (toLp 2 (q₂, D₂) : Ambient (rank := rank) U) ∈ weakGraph U :=
      (weakGraph U).add_mem ((weakGraph U).smul_mem a hz₁)
        ((weakGraph U).smul_mem b hz₂)
    exact (mem_weakGraph_iff (rank := rank) U
      (a • (toLp 2 (q₁, D₁) : Ambient (rank := rank) U) +
        b • (toLp 2 (q₂, D₂) : Ambient (rank := rank) U))).mp hz
  · calc
      ‖a • D₁ + b • D₂‖ ≤ ‖a • D₁‖ + ‖b • D₂‖ := norm_add_le _ _
      _ = a * ‖D₁‖ + b * ‖D₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hD₁ ha)
        (mul_le_mul_of_nonneg_left hD₂ hb)
      _ = M := by rw [← add_mul, hab, one_mul]

/-- Every time of the actual affine path has an actual weak gradient,
with the very same uniform bound as the partition nodes. -/
theorem path_has_bounded_weakGradient (M : ℝ)
    (time : ℕ → ℝ) (S : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure U))
    {n : ℕ} (htime : StrictMono time) (hn : 0 < n)
    (hnode : ∀ j ≤ n, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U (S j) D ∧ ‖D‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (time 0) (time n)) :
    ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U
        (DiscreteInterpolation.path time S n t : Lp (MatrixFiber rank) 2 (domainMeasure U))
        D ∧ ‖D‖ ≤ M := by
  let K : Set (Lp (MatrixFiber rank) 2 (domainMeasure U)) :=
    {q | ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U q D ∧ ‖D‖ ≤ M}
  have hh := DiscreteGaugeCompactness.path_mem_segmentHull time S htime hn
    (K := K) hnode ht
  obtain ⟨⟨⟨q₁, q₂⟩, c⟩, ⟨⟨h₁, h₂⟩, hc⟩, he⟩ := hh
  rw [← he]
  exact (convex_gradientBoundedSet (rank := rank) U M).add_smul_mem h₁
    (by simpa only [add_sub_cancel] using h₂) hc

/-- Strong temporal convergence preserves the spatial weak derivative
bound at every time, by proved closedness of the actual weak graph bound. -/
theorem weakGradient_at_each_time_of_uniform_limit
    {T M : ℝ} (hT : 0 < T)
    (time : ℕ → ℕ → ℝ)
    (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 (domainMeasure U)) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (hnode : ∀ m j, j ≤ N m →
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        WeakGradient U (S m j) D ∧ ‖D‖ ≤ M)
    {φ : ℕ → ℕ} {f : Icc (0 : ℝ) T → Lp (MatrixFiber rank) 2 (domainMeasure U)}
    (hlim : TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
      DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop) :
    ∀ t : Icc (0 : ℝ) T, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U (f t) D ∧ ‖D‖ ≤ M := by
  intro t
  apply (Spatial.WeakGradientLimit.isClosed_exists_weakGradient_norm_le
    (rank := rank) U M).mem_of_tendsto (hlim.tendsto_at t)
  apply Eventually.of_forall
  intro m
  have hN : 0 < N (φ m) := by
    by_contra hn
    have heq : N (φ m) = 0 := by omega
    have hzero : T = 0 := by rw [← hfinish (φ m), heq, hstart (φ m)]
    exact hT.ne' hzero
  apply path_has_bounded_weakGradient U M (time (φ m)) (S (φ m))
    (htime (φ m)) hN (hnode (φ m))
  simpa only [hstart (φ m), hfinish (φ m)] using t.property

/-- On an open domain, the same uniform temporal limit has an actual
strongly measurable spatial gradient in L-infinity for any interval
measure. No gradient measurability or selection hypothesis is supplied. -/
theorem exists_spatial_gradient_of_uniform_limit (hU : IsOpen U)
    {T M : ℝ} (hT : 0 < T)
    (time : ℕ → ℕ → ℝ)
    (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 (domainMeasure U)) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (hnode : ∀ m j, j ≤ N m →
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        WeakGradient U (S m j) D ∧ ‖D‖ ≤ M)
    {φ : ℕ → ℕ} {f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 (domainMeasure U))}
    (hlim : TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
      DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop)
    (ν : Measure (Icc (0 : ℝ) T)) :
    ∃ D : Icc (0 : ℝ) T → Lp (CoefficientFiber rank) 2 (domainMeasure U),
      StronglyMeasurable D ∧ (∀ t, WeakGradient U (f t) (D t)) ∧
        (∀ t, ‖D t‖ ≤ M) ∧ MemLp D ∞ ν := by
  exact SpatialGradientMeasurability.exists_stronglyMeasurable_gradient_memLp_top
    ν hU f f.continuous.stronglyMeasurable
    (weakGradient_at_each_time_of_uniform_limit U hT time S N htime hstart hfinish hnode hlim)

local instance finite_ball (x₀ : Domain) (R : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ R)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsFiniteMeasure (domainMeasure U)] in
/-- The same constructed temporal limit retains the actual spatial weak
derivative bound at every time, as well as its same velocity and trace. -/
theorem exists_compact_target_path_with_spatial_temporal_regularity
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
      ∃ D : Icc (0 : ℝ) T → Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂(domainMeasure (ball x₀ R)), f t x ∈ G) ∧
      StronglyMeasurable D ∧
      (∀ t : Icc (0 : ℝ) T, WeakGradient (ball x₀ R) (f t) (D t)) ∧
      (∀ t : Icc (0 : ℝ) T, ‖D t‖ ≤ M) ∧
      (∀ ν : Measure (Icc (0 : ℝ) T), MemLp D ∞ ν) ∧
      ‖v‖ ^ 2 ≤ C ^ 2 * (∫ u in 0..T, ‖F u‖ ^ 2) ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
        (∀ z : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) 2 (volume : Measure ℝ), Tendsto
          (fun m => inner ℝ
            (DiscreteVelocityLimit.velocityLp (time (φ m)) (S (φ m)) (N (φ m))) z)
          l (𝓝 (inner ℝ v z))) ∧
        (∀ t : Icc (0 : ℝ) T, f t - S₀ = ∫ u in 0..(t : ℝ), v u) ∧
        DiscreteTemporalRegularity.extendPath f S₀ 0 = S₀ ∧
        ContinuousOn (DiscreteTemporalRegularity.extendPath f S₀) (Icc 0 T) ∧
        MemLp (fun t => v t) 2 (volume.restrict (Icc 0 T)) ∧
        Model.HasWeakTimeDerivative (DiscreteTemporalRegularity.extendPath f S₀) v T ∧
        PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
          (DiscreteTemporalRegularity.extendPath f S₀) 0 T := by
  obtain ⟨f, φ, v, hφ, hlim, hf₀, hfG, hv, hrest⟩ :=
    SpatialTemporalGaugeLimit.exists_compact_target_path_with_temporal_regularity
      x₀ hR hT hC time S A N htime hstart hfinish F hF hinc hstability
      hnodegrad hG hnodeG mesh hmesh hmeshlim S₀ hinitial
  obtain ⟨D, hDm, hD, hDb⟩ :=
    SpatialGradientMeasurability.exists_stronglyMeasurable_gradient isOpen_ball
      f f.continuous.stronglyMeasurable
      (weakGradient_at_each_time_of_uniform_limit (ball x₀ R) hT time S N
        htime hstart hfinish hnodegrad hlim)
  exact ⟨f, φ, v, D, hφ, hlim, hf₀, hfG, hDm, hD, hDb,
    fun ν => memLp_top_of_bound (μ := ν) hDm.aestronglyMeasurable M
      (Eventually.of_forall hDb), hv, hrest⟩

end
end YangMillsUniqueness.SpatialGradientPath
