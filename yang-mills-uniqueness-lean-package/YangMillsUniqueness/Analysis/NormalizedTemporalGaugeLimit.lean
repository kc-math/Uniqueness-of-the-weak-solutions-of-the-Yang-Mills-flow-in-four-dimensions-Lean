import YangMillsUniqueness.Analysis.ClosedGroupTemporalLimit
import YangMillsUniqueness.Analysis.MeanZeroTemporalLimit
import YangMillsUniqueness.Geometry.ClosedGroupMinimizingRotation

/-!
# Full temporal compactness with a mean-zero Lie-valued generator

The additional node hypothesis is the actual constant-rotation minimum,
not stationarity or mean zero of a limiting field. Such rotations are
constructed in ClosedGroupMinimizingRotation. The proved first variation,
weak/strong limiting argument and Lie identification give zero spatial
mean for the same generator. All original compactness, trace, spatial
derivative, weak-limit and energy conclusions are preserved.

Constructing the small H1 Coulomb nodes and realizing the geometric flow
remain separate tasks.
-/

namespace YangMillsUniqueness.NormalizedTemporalGaugeLimit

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

theorem exists_path_with_mean_zero_generator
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
    (hmin : ∀ m j, j < N m → ∀ b ∈ G.carrier,
      (∫ x, ‖MatrixFiber.transpose (S m j x)*S m (j+1) x-1‖^2 ∂domainMeasure (ball c r)) ≤
        ∫ x, ‖MatrixFiber.transpose (S m j x)*S m (j+1) x-b‖^2 ∂domainMeasure (ball c r))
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
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), (∫ x, s t x ∂domainMeasure (ball c r)) = 0) ∧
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
  obtain ⟨f, φ, v, D, s, hφ, hlim, hf₀, hfG, hDm, hD, hDb, hDlp, hv,
    hsv, hs, hsn, hseq, l, hl, hle, hweak, hrep, hreg⟩ :=
    ClosedGroupTemporalLimit.exists_path_with_lie_generator G c hr hT hC
      time S A N htime hstart hfinish F hF hinc hstability hnodegrad hnodeG mesh hmesh hmeshlim S₀ hinitial
  letI : NeBot l := hl
  have hlocal (m j : ℕ) (hj : j < N m) :
      MemLp F 2 (volume.restrict (Icc (time m j) (time m (j+1)))) := by
    apply hF.mono_measure
    apply Measure.restrict_mono_set
    apply Icc_subset_Icc
    · rw [← hstart m]
      exact (htime m).monotone (Nat.zero_le j)
    · rw [← hfinish m]
      exact (htime m).monotone (Nat.succ_le_of_lt hj)
  have hb (m : ℕ) :
      ‖DiscreteVelocityLimit.velocityLp (time (φ m)) (S (φ m)) (N (φ m))‖ ≤
        Real.sqrt (C^2*(∫ u in 0..T, ‖F u‖^2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [DiscreteVelocityLimit.velocityLp_norm_sq _ _ _ (htime (φ m))]
    simpa only [hstart (φ m), hfinish (φ m)] using
      DiscreteGroupLimit.discrete_energy_le_physical_energy hC (htime (φ m))
        (hlocal (φ m)) (hinc (φ m)) (hstability (φ m))
  have hgen : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (s t =ᵐ[domainMeasure (ball c r)] fun x =>
        MatrixFiber.transpose (ContinuousTimeLpTest.clamped hT.le f t x)*v t x) ∧
      ∀ᵐ x ∂domainMeasure (ball c r), s t x ∈ G.lie := by
    filter_upwards [hseq, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have he : ContinuousTimeLpTest.clamped hT.le f t = DiscreteTemporalRegularity.extendPath f S₀ t := by
      dsimp only [ContinuousTimeLpTest.clamped]
      rw [projIcc_of_mem hT.le ⟨htI.1.le, htI.2.le⟩,
        DiscreteTemporalRegularity.extendPath_of_mem f S₀ t ⟨htI.1.le, htI.2.le⟩]
    refine ⟨?_, ht.2.mono (fun x hx => hx.2.1)⟩
    filter_upwards [ht.2] with x hx
    rw [he]
    exact hx.1
  have hmean := MeanZeroTemporalLimit.ae_mean_zero_of_minimizing_nodes G hT.le
    time S N htime hnodeG hmin f φ v s hlim hb hle hweak hgen
  exact ⟨f, φ, v, D, s, hφ, hlim, hf₀, hfG, hDm, hD, hDb, hDlp, hv,
    hsv, hs, hsn, hmean, hseq, l, hl, hle, hweak, hrep, hreg⟩

end
end YangMillsUniqueness.NormalizedTemporalGaugeLimit
