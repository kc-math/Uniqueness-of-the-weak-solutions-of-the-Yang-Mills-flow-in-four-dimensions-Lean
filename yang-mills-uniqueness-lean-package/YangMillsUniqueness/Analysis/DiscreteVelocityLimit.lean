import YangMillsUniqueness.Analysis.DiscreteGroupLimit
import YangMillsUniqueness.Analysis.WeakTimeDerivative

/-!
# An actual L2 velocity for the discrete gauge limit

The velocity is the L2 class of the already constructed finite step field.
Its norm square is identified with the genuine discrete energy, and its
Bochner primitive is the actual affine path. The Hilbert weak compactness
and primitive-identification theorem then constructs a velocity for the
strong limit. The stronger interfaces retain the constructed weak limit
filter for the very same velocity, allowing subsequent normalization
identities to pass to that velocity. No weak convergence is assumed.

The final result combines this with the constructed closed-target-valued
continuous limit. Spatial compactness of the node fields remains an explicit
Rellich input. Identification of the limiting velocity with a spatially
Sobolev gauge generator is a separate step.
-/

namespace YangMillsUniqueness.DiscreteVelocityLimit
noncomputable section
open Set Filter MeasureTheory Geometry
open scoped Topology BigOperators ENNReal

section Velocity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The actual global L2 class of the constructed interpolation velocity. -/
def velocityLp (time : ℕ → ℝ) (S : ℕ → H) (n : ℕ) : Lp H 2 (volume : Measure ℝ) :=
  (DiscreteInterpolation.stepVelocity_memLp time S n).toLp
    (DiscreteInterpolation.stepVelocity time S n)

omit [CompleteSpace H] in
/-- The L2 representative agrees almost everywhere with the constructed
finite step field; no simultaneous pointwise representative is presumed. -/
theorem velocityLp_ae (time : ℕ → ℝ) (S : ℕ → H) (n : ℕ) :
    velocityLp time S n =ᵐ[volume] DiscreteInterpolation.stepVelocity time S n :=
  (DiscreteInterpolation.stepVelocity_memLp time S n).coeFn_toLp

omit [CompleteSpace H] in
/-- The Hilbert L2 norm square is exactly the proved discrete energy. -/
theorem velocityLp_norm_sq (time : ℕ → ℝ) (S : ℕ → H) (n : ℕ)
    (htime : StrictMono time) :
    ‖velocityLp time S n‖ ^ 2 =
      ∑ j ∈ Finset.range n, ‖S (j + 1) - S j‖ ^ 2 / (time (j + 1) - time j) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    (∫ t, inner ℝ (velocityLp time S n t) (velocityLp time S n t)) =
        ∫ t, ‖DiscreteInterpolation.stepVelocity time S n t‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [velocityLp_ae time S n] with t ht
      rw [ht, real_inner_self_eq_norm_sq]
    _ = _ := DiscreteInterpolation.stepVelocity_energy time S n htime

omit [CompleteSpace H] in
/-- The actual L2 representative has exactly the same primitive as the
raw step velocity, including the prescribed initial node. -/
theorem path_eq_primitive_velocityLp (time : ℕ → ℝ) (S : ℕ → H) (n : ℕ) (t : ℝ) :
    DiscreteInterpolation.path time S n t - S 0 = ∫ u in time 0..t, velocityLp time S n u := by
  simp only [DiscreteInterpolation.path, add_sub_cancel_left]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [velocityLp_ae time S n] with u hu
  intro _
  exact hu.symm

/-- A strong limit of the actual discrete paths has an actual global L2
velocity, with the physical energy bound. Weak convergence of velocities
is obtained internally by Hilbert compactness and is retained on a
nontrivial refinement of the sequence filter. It is not a premise. -/
theorem exists_weak_velocity_of_discrete_path_limit
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → H) (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j + 1) - A m j = ∫ u in time m j..time m (j + 1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j + 1) - S m j‖ ≤ C * ‖A m (j + 1) - A m j‖)
    (S₀ : H) (hinitial : ∀ m, S m 0 = S₀)
    (curve : ℝ → H)
    (hlimit : ∀ t ∈ Icc 0 T,
      Tendsto (fun m => DiscreteInterpolation.path (time m) (S m) (N m) t) atTop (𝓝 (curve t))) :
    ∃ v : Lp H 2 volume,
      ‖v‖ ^ 2 ≤ C ^ 2 * (∫ u in 0..T, ‖F u‖ ^ 2) ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
        (∀ z : Lp H 2 volume, Tendsto
          (fun m => inner ℝ (velocityLp (time m) (S m) (N m)) z) l (𝓝 (inner ℝ v z))) ∧
        ∀ t ∈ Icc 0 T, curve t - S₀ = ∫ u in 0..t, v u := by
  let M := C ^ 2 * ∫ u in 0..T, ‖F u‖ ^ 2
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg C)
    (intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _))
  have hlocal (m j : ℕ) (hj : j < N m) :
      MemLp F 2 (volume.restrict (Icc (time m j) (time m (j + 1)))) := by
    apply hF.mono_measure
    apply Measure.restrict_mono_set
    apply Icc_subset_Icc
    · rw [← hstart m]
      exact (htime m).monotone (Nat.zero_le j)
    · rw [← hfinish m]
      exact (htime m).monotone (Nat.succ_le_of_lt hj)
  have hbound (m : ℕ) : ‖velocityLp (time m) (S m) (N m)‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [velocityLp_norm_sq _ _ _ (htime m)]
    simpa only [M, hstart m, hfinish m] using
      DiscreteGroupLimit.discrete_energy_le_physical_energy hC (htime m)
        (hlocal m) (hinc m) (hstability m)
  have hprimitive (m : ℕ) (t : ℝ) (_ht : t ∈ Icc 0 T) :
      DiscreteInterpolation.path (time m) (S m) (N m) t - S₀ =
        ∫ u in 0..t, velocityLp (time m) (S m) (N m) u := by
    simpa only [hstart m, hinitial m] using path_eq_primitive_velocityLp (time m) (S m) (N m) t
  obtain ⟨v, hv, l, hl, hle, hweak, hrep⟩ :=
    WeakTimeDerivative.exists_L2_velocity_with_weak_limit hbound hprimitive hlimit
  refine ⟨v, ?_, l, hl, hle, hweak, hrep⟩
  have hs := (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg M)).mpr hv
  rwa [Real.sq_sqrt hM] at hs


/-- A strong limit of the actual discrete paths has an actual global L2
velocity, with the physical energy bound. Weak convergence of velocities
is obtained internally by Hilbert compactness and is not a premise. -/
theorem exists_velocity_of_discrete_path_limit
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → H) (A : ℕ → ℕ → V) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m))
    (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (F : ℝ → V) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → A m (j + 1) - A m j = ∫ u in time m j..time m (j + 1), F u)
    (hstability : ∀ m j, j < N m → ‖S m (j + 1) - S m j‖ ≤ C * ‖A m (j + 1) - A m j‖)
    (S₀ : H) (hinitial : ∀ m, S m 0 = S₀)
    (curve : ℝ → H)
    (hlimit : ∀ t ∈ Icc 0 T,
      Tendsto (fun m => DiscreteInterpolation.path (time m) (S m) (N m) t) atTop (𝓝 (curve t))) :
    ∃ v : Lp H 2 volume,
      ‖v‖ ^ 2 ≤ C ^ 2 * (∫ u in 0..T, ‖F u‖ ^ 2) ∧
      ∀ t ∈ Icc 0 T, curve t - S₀ = ∫ u in 0..t, v u := by
  obtain ⟨v, hv, _l, _hl, _hle, _hweak, hrep⟩ :=
    exists_weak_velocity_of_discrete_path_limit hT hC time S A N htime hstart hfinish
      F hF hinc hstability S₀ hinitial curve hlimit
  exact ⟨v, hv, hrep⟩

end Velocity

section GroupVelocity
variable {X V : Type*} [MeasurableSpace X] (μ : Measure X) {rank : ℕ}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The complete time-compactness conclusion for the actual discrete gauge
paths: a continuous L2 limit, the closed fibre constraint at every time,
the initial trace, and a constructed energy-bounded L2 time velocity with
its genuine Bochner primitive equation. The same limiting velocity is
retained as the weak limit of the extracted paths’ actual step velocities
on a nontrivial filter refining `atTop`. -/
theorem exists_group_valued_path_and_weak_velocity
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
      ∃ v : Lp (Lp (MatrixFiber rank) 2 μ) 2 volume,
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂μ, f t x ∈ G) ∧
      ‖v‖ ^ 2 ≤ C ^ 2 * (∫ u in 0..T, ‖F u‖ ^ 2) ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
        (∀ z : Lp (Lp (MatrixFiber rank) 2 μ) 2 volume, Tendsto
          (fun m => inner ℝ (velocityLp (time (φ m)) (S (φ m)) (N (φ m))) z)
          l (𝓝 (inner ℝ v z))) ∧
        ∀ t : Icc (0 : ℝ) T, f t - S₀ = ∫ u in 0..(t : ℝ), v u := by
  obtain ⟨f, φ, hφ, hlim, hf0, _hfT, hfG⟩ :=
    DiscreteGroupLimit.exists_group_valued_path_limit μ hT hC time S A N htime hstart hfinish
      F hF hinc hstability hK hnodeK hG hnodeG mesh hmesh hmeshlim S₀ hinitial
  let curve : ℝ → Lp (MatrixFiber rank) 2 μ :=
    fun t => if ht : t ∈ Icc 0 T then f ⟨t, ht⟩ else S₀
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun m => DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t)
        atTop (𝓝 (curve t)) := by
    simpa only [curve, dite_eq_left ht] using hlim.tendsto_at ⟨t, ht⟩
  obtain ⟨v, hv, l, hl, hle, hweak, hrep⟩ := exists_weak_velocity_of_discrete_path_limit hT hC
    (fun m => time (φ m)) (fun m => S (φ m)) (fun m => A (φ m)) (fun m => N (φ m))
    (fun m => htime (φ m)) (fun m => hstart (φ m)) (fun m => hfinish (φ m))
    F hF (fun m => hinc (φ m)) (fun m => hstability (φ m))
    S₀ (fun m => hinitial (φ m)) curve hc
  refine ⟨f, φ, v, hφ, hlim, hf0, hfG, hv, l, hl, hle, hweak, ?_⟩
  intro t
  simpa only [curve, dite_eq_left t.property] using hrep t t.property


/-- The complete time-compactness conclusion for the actual discrete gauge
paths: a continuous L2 limit, the closed fibre constraint at every time,
the initial trace, and a constructed energy-bounded L2 time velocity with
its genuine Bochner primitive equation. -/
theorem exists_group_valued_path_and_velocity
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
      ∃ v : Lp (Lp (MatrixFiber rank) 2 μ) 2 volume,
      StrictMono φ ∧
      TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
        DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop ∧
      f ⟨0, le_rfl, hT.le⟩ = S₀ ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂μ, f t x ∈ G) ∧
      ‖v‖ ^ 2 ≤ C ^ 2 * (∫ u in 0..T, ‖F u‖ ^ 2) ∧
      ∀ t : Icc (0 : ℝ) T, f t - S₀ = ∫ u in 0..(t : ℝ), v u := by
  obtain ⟨f, φ, v, hφ, hlim, hf0, hfG, hv, _l, _hl, _hle, _hweak, hrep⟩ :=
    exists_group_valued_path_and_weak_velocity μ hT hC time S A N htime hstart hfinish
      F hF hinc hstability hK hnodeK hG hnodeG mesh hmesh hmeshlim S₀ hinitial
  exact ⟨f, φ, v, hφ, hlim, hf0, hfG, hv, hrep⟩

end GroupVelocity
end
end YangMillsUniqueness.DiscreteVelocityLimit
