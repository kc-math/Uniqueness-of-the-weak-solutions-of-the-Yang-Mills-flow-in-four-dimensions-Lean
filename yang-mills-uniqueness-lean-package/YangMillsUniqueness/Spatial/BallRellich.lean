import YangMillsUniqueness.Spatial.BoundaryLayer
import YangMillsUniqueness.Spatial.WeakCutoff
import YangMillsUniqueness.Spatial.GlobalRellich
import YangMillsUniqueness.Analysis.ClosedTargetLimit

/-!
# Spatial compactness of bounded weak gauge fields on a ball

A uniform pointwise matrix bound and a uniform L2 bound on the actual
weak gradient imply relative compactness in the ball's L2 space. A single
inner cutoff approximates the whole family in L2. The cutoff fields have
global weak gradients, bounded norms, and common compact support; the
proved global Rellich theorem applies. Restriction and finite nets finish
the proof. No critical L4 estimate or Sobolev extension operator is used.
-/

namespace YangMillsUniqueness.Spatial.BallRellich
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakCutoff BoundaryLayer
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000

variable {rank : ℕ}
local instance finite_ball (x₀ : Domain) (R : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ R)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- A bounded family of actual weak Sobolev fields is totally bounded in
spatial L2. The pointwise bound is available for compact-group gauges. -/
theorem totallyBounded_of_uniform_bounds (x₀ : Domain) {R K M : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K)
    (S : Set (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))))
    (hbound : ∀ q ∈ S, ∀ᵐ x ∂domainMeasure (ball x₀ R), ‖q x‖ ≤ K)
    (hgrad : ∀ q ∈ S, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
      WeakGradient (ball x₀ R) q D ∧ ‖D‖ ≤ M) : TotallyBounded S := by
  apply CompactApproximation.totallyBounded_of_uniform_approximations
  intro ε hε
  obtain ⟨φ, hφU, herror⟩ := exists_cutoff_small_error (rank := rank) x₀ hR hK hε
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ : Domain → ℝ) := φ.contDiff
  have hφ1 : ContDiff ℝ 1 (φ : Domain → ℝ) := φ.contDiff
  have hφbound : ∀ x ∈ ball x₀ R, ‖φ x‖ ≤ 1 := by
    intro x _hx
    rw [Real.norm_of_nonneg φ.nonneg]
    exact φ.le_one
  obtain ⟨L, hL, hdφ⟩ := exists_scalarGradient_bound hφ1 φ.hasCompactSupport
  have hdφU : ∀ x ∈ ball x₀ R, ‖scalarGradient (φ : Domain → ℝ) x‖ ≤ L :=
    fun x _ => hdφ x
  let Q := Real.sqrt (K ^ 2 * (domainMeasure (ball x₀ R)).real univ)
  have hQ (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) (hq : q ∈ S) :
      ‖q‖ ≤ Q := Real.le_sqrt_of_sq_le (norm_sq_le_of_ae_bound q (hbound q hq))
  let F : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)) →
      Lp (MatrixFiber rank) 2 (volume : Measure Domain) := fun q =>
    cutoffValueLp measurableSet_ball φ.continuous hφU (Lp.memLp q) hφbound
  have hFae (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))) :
      F q =ᵐ[volume] fun x => φ x • q x :=
    cutoffValueLp_ae measurableSet_ball φ.continuous hφU (Lp.memLp q) hφbound
  have hFbound : ∀ v ∈ F '' S, ‖v‖ ≤ Q := by
    rintro _ ⟨q, hq, rfl⟩
    have hn := norm_cutoffValueLp_le measurableSet_ball φ.continuous hφU (Lp.memLp q) hφbound
    simp only [Lp.toLp_coeFn] at hn
    exact hn.trans (hQ q hq)
  have hFsupp : ∀ v ∈ F '' S, ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → v x = 0 := by
    rintro _ ⟨q, _hq, rfl⟩
    filter_upwards [hFae q] with x hx
    intro hxout
    rw [hx, image_eq_zero_of_notMem_tsupport
      (fun ht => hxout (ball_subset_closedBall (hφU ht))), zero_smul]
  have hFgrad : ∀ v ∈ F '' S, ∃ D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      WeakGradient univ v D ∧ ‖D‖ ≤ L * Q + M := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨D, hweak, hD⟩ := hgrad q hq
    let D' := cutoffGradientLp measurableSet_ball hφ1 hφU (Lp.memLp q) (Lp.memLp D)
      hφbound hL hdφU
    refine ⟨D', ?_, ?_⟩
    · exact weakGradient_cutoffLp measurableSet_ball hφ φ.hasCompactSupport hφU
        (Lp.memLp q) (Lp.memLp D) hweak hφbound hL hdφU
    · have hn := norm_cutoffGradientLp_le measurableSet_ball hφ1 hφU
        (Lp.memLp q) (Lp.memLp D) hφbound hL hdφU
      simp only [Lp.toLp_coeFn] at hn
      exact hn.trans (add_le_add (mul_le_mul_of_nonneg_left (hQ q hq) hL) hD)
  have ht := GlobalRellich.totallyBounded_of_support_norm_gradient_bound x₀ R Q (L * Q + M)
    (F '' S) hFbound hFsupp hFgrad
  refine ⟨restrictBall x₀ R '' (F '' S), ht.image (restrictBall x₀ R).uniformContinuous, ?_⟩
  intro q hq
  refine ⟨restrictBall x₀ R (F q), mem_image_of_mem _ (mem_image_of_mem _ hq), ?_⟩
  rw [dist_eq_norm]
  exact herror q (F q) (hbound q hq) (hFae q)

/-- The compact closure required for choosing a common spatial node set
is derived from the actual field and gradient bounds. -/
theorem isCompact_closure_of_uniform_bounds (x₀ : Domain) {R K M : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K)
    (S : Set (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))))
    (hbound : ∀ q ∈ S, ∀ᵐ x ∂domainMeasure (ball x₀ R), ‖q x‖ ≤ K)
    (hgrad : ∀ q ∈ S, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
      WeakGradient (ball x₀ R) q D ∧ ‖D‖ ≤ M) : IsCompact (closure S) :=
  (totallyBounded_of_uniform_bounds x₀ hR hK S hbound hgrad).closure.isCompact_of_isClosed
    isClosed_closure

/-- For a compact matrix target the pointwise bound is automatic, and
every member of the constructed compact closure retains the target
constraint almost everywhere. This applies to compact structure groups. -/
theorem compact_target_closure (x₀ : Domain) {R M : ℝ} (hR : 0 < R)
    {G : Set (MatrixFiber rank)} (hG : IsCompact G)
    (S : Set (Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R))))
    (htarget : ∀ q ∈ S, ∀ᵐ x ∂domainMeasure (ball x₀ R), q x ∈ G)
    (hgrad : ∀ q ∈ S, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)),
      WeakGradient (ball x₀ R) q D ∧ ‖D‖ ≤ M) :
    IsCompact (closure S) ∧
      ∀ q ∈ closure S, ∀ᵐ x ∂domainMeasure (ball x₀ R), q x ∈ G := by
  obtain ⟨K, hK, hbound⟩ := hG.isBounded.exists_pos_norm_le
  refine ⟨isCompact_closure_of_uniform_bounds x₀ hR hK.le S ?_ hgrad, ?_⟩
  · intro q hq
    exact (htarget q hq).mono fun x hx => hbound (q x) hx
  · exact closure_minimal htarget (ClosedTargetLimit.isClosed_ae_mem hG.isClosed)

end
end YangMillsUniqueness.Spatial.BallRellich
