import YangMillsUniqueness.Analysis.SpatialGradientPath
import YangMillsUniqueness.Analysis.TemporalGaugeGenerator

/-!
# The constructed spatial-temporal limit has a Lie-valued generator

Specialize the actual compactness construction to a closed orthogonal
matrix group, and construct the temporal generator from its same L2
velocity. All spatial derivatives, the initial trace, the extracted
subsequence, the weak-limit filter and physical energy bound are retained.

The small H1 static Coulomb nodes and limiting mean-zero identity remain
separate obligations. They are not assumed or asserted here.
-/

namespace YangMillsUniqueness.ClosedGroupTemporalLimit

noncomputable section
open Set Filter MeasureTheory Geometry Metric
open Spatial Spatial.WeakCoulombAlignment
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem exists_path_with_lie_generator
    (G : ClosedMatrixGroup rank) (c : Domain) {r M : ℝ} (hr : 0 < r)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j+1)-A m j = ∫ u in time m j..time m (j+1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j+1)-S m j‖ ≤ C*‖A m (j+1)-A m j‖)
    (hnodegrad : ∀ m j, j ≤ N m →
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
        WeakGradient (ball c r) (S m j) D ∧ ‖D‖ ≤ M)
    (hnodeG : ∀ m j, j ≤ N m → ∀ᵐ x ∂domainMeasure (ball c r), S m j x ∈ G.carrier)
    (mesh : ℕ → ℝ)
    (hmesh : ∀ m j, j < N m → time m (j+1)-time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0))
    (S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) (hinitial : ∀ m, S m 0 = S₀) :
    ∃ f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))),
      ∃ φ : ℕ → ℕ,
      ∃ v : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 volume,
      ∃ D : Icc (0 : ℝ) T → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      ∃ s : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 volume,
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂domainMeasure (ball c r), f t x ∈ G.carrier) ∧
      StronglyMeasurable D ∧
      (∀ t : Icc (0 : ℝ) T, WeakGradient (ball c r) (f t) (D t)) ∧
      (∀ t : Icc (0 : ℝ) T, ‖D t‖ ≤ M) ∧
      (∀ ν : Measure (Icc (0 : ℝ) T), MemLp D ∞ ν) ∧
      ‖v‖^2 ≤ C^2*(∫ u in 0..T, ‖F u‖^2) ∧
      ‖s‖^2 ≤ C^2*(∫ u in 0..T, ‖F u‖^2) ∧
      ‖s‖ = ‖v‖ ∧ (∀ᵐ t, ‖s t‖ = ‖v t‖) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasDerivAt (DiscreteTemporalRegularity.extendPath f S₀) (v t) t ∧
        ∀ᵐ x ∂domainMeasure (ball c r),
          s t x = MatrixFiber.transpose (DiscreteTemporalRegularity.extendPath f S₀ t x)*v t x ∧
          s t x ∈ G.lie ∧
          v t x = DiscreteTemporalRegularity.extendPath f S₀ t x*s t x) ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
        (∀ z : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 volume, Tendsto
          (fun m => inner ℝ
            (DiscreteVelocityLimit.velocityLp (time (φ m)) (S (φ m)) (N (φ m))) z)
          l (𝓝 (inner ℝ v z))) ∧
        (∀ t : Icc (0 : ℝ) T, f t-S₀ = ∫ u in 0..(t : ℝ), v u) ∧
        DiscreteTemporalRegularity.extendPath f S₀ 0 = S₀ ∧
        ContinuousOn (DiscreteTemporalRegularity.extendPath f S₀) (Icc 0 T) ∧
        MemLp (fun t => v t) 2 (volume.restrict (Icc 0 T)) ∧
        Model.HasWeakTimeDerivative (DiscreteTemporalRegularity.extendPath f S₀) v T ∧
        PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
          (DiscreteTemporalRegularity.extendPath f S₀) 0 T := by
  obtain ⟨f, φ, v, D, hφ, hlim, hf₀, hfG, hDm, hD, hDb, hDlp, hv,
    l, hl, hle, hweak, hrep, hreg⟩ :=
    SpatialGradientPath.exists_compact_target_path_with_spatial_temporal_regularity
      c hr hT hC time S A N htime hstart hfinish F hF hinc hstability
      hnodegrad G.isCompact_carrier hnodeG mesh hmesh hmeshlim S₀ hinitial
  obtain ⟨s, hs, hsn, hseq⟩ :=
    TemporalGaugeGenerator.exists_generator G hT.le f S₀ v hf₀ hfG hrep
  have hsbound : ‖s‖^2 ≤ C^2*(∫ u in 0..T, ‖F u‖^2) := by rwa [hs]
  exact ⟨f, φ, v, D, s, hφ, hlim, hf₀, hfG, hDm, hD, hDb, hDlp, hv,
    hsbound, hs, hsn, hseq, l, hl, hle, hweak, hrep, hreg⟩

end
end YangMillsUniqueness.ClosedGroupTemporalLimit
