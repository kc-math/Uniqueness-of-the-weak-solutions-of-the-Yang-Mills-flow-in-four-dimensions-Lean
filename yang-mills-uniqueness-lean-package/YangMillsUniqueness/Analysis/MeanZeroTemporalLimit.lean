import YangMillsUniqueness.Analysis.WeakHorizontalLimit
import YangMillsUniqueness.Analysis.DiscreteHorizontal
import YangMillsUniqueness.Geometry.LieMean

/-!
# The same limiting temporal generator has zero spatial mean

Actual constant minimization supplies every discrete Lie-direction test.
Exact affine skew cancellation passes these to strong L2 time tests, and
the retained weak velocity limit gives limiting orthogonality. A finite
basis of the actual Lie algebra then forces the whole Bochner mean to be
zero, using the separately proved Lie-valuedness of the same generator.
-/

namespace YangMillsUniqueness.MeanZeroTemporalLimit

noncomputable section
open Set Filter MeasureTheory Geometry
open scoped Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem ae_mean_zero_of_minimizing_nodes (G : ClosedMatrixGroup rank)
    {T C : ℝ} (hT : 0 ≤ T)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 μ) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hnodeG : ∀ m j, j ≤ N m → ∀ᵐ x ∂μ, S m j x ∈ G.carrier)
    (hmin : ∀ m j, j < N m → ∀ b ∈ G.carrier,
      (∫ x, ‖MatrixFiber.transpose (S m j x)*S m (j+1) x-1‖^2 ∂μ) ≤
        ∫ x, ‖MatrixFiber.transpose (S m j x)*S m (j+1) x-b‖^2 ∂μ)
    (f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μ)) (φ : ℕ → ℕ)
    (v s : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ))
    (hlim : TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
      DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop)
    (hb : ∀ m, ‖DiscreteVelocityLimit.velocityLp (time (φ m)) (S (φ m)) (N (φ m))‖ ≤ C)
    {l : Filter ℕ} [NeBot l] (hle : l ≤ atTop)
    (hw : ∀ z : Lp (Lp (MatrixFiber rank) 2 μ) 2 (volume : Measure ℝ),
      Tendsto (fun m => inner ℝ
        (DiscreteVelocityLimit.velocityLp (time (φ m)) (S (φ m)) (N (φ m))) z) l (𝓝 (inner ℝ v z)))
    (hgen : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (s t =ᵐ[μ] fun x => MatrixFiber.transpose (ContinuousTimeLpTest.clamped hT f t x)*v t x) ∧
      ∀ᵐ x ∂μ, s t x ∈ G.lie) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), (∫ x, s t x ∂μ) = 0 := by
  let B := Module.finBasis ℝ G.lie
  let q : ℕ → C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μ) := fun m =>
    ⟨fun t => DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t,
      (DiscreteInterpolation.continuous_path _ _ _).comp continuous_subtype_val⟩
  have hq : Tendsto q l (𝓝 f) :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mpr hlim).mono_left hle
  have htest (i : Fin (Module.finrank ℝ G.lie)) :
      ∀ᵐ t ∂volume.restrict (Icc 0 T), inner ℝ (v t)
        (MatrixRotationLp.right (B i).val (ContinuousTimeLpTest.clamped hT f t)) = 0 := by
    apply WeakHorizontalLimit.ae_orthogonal_of_weak_limit hT (MatrixRotationLp.right (B i).val) hb hw hq
    intro m
    apply DiscreteHorizontal.velocityLp_orthogonal
      (MatrixRotationLp.right (B i).val)
      (MatrixRotationLp.inner_self_right_skew (B i).val (G.lie_skew (B i).property))
      hT (time (φ m)) (S (φ m)) (N (φ m)) (htime (φ m))
    intro j hj
    exact MatrixRotationLp.stationary_increment_of_minimum G
      ⟨S (φ m) j, hnodeG (φ m) j hj.le⟩ (S (φ m) (j+1)) (hmin (φ m) j hj) (B i).val (B i).property
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i : Fin (Module.finrank ℝ G.lie),
      inner ℝ (v t) (MatrixRotationLp.right (B i).val (ContinuousTimeLpTest.clamped hT f t)) = 0 := by
    apply ae_all_iff.mpr
    intro i
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (htest i)] with t ht htI
    exact ht ⟨htI.1.le, htI.2.le⟩
  filter_upwards [hall, hgen] with t ht hg
  have hz := LieMean.mean_eq_zero_of_basis G B (s t)
    (ContinuousTimeLpTest.clamped hT f t) (v t) hg.2 hg.1 ht
  simpa only [LieMean.mean_apply] using hz

end
end YangMillsUniqueness.MeanZeroTemporalLimit
