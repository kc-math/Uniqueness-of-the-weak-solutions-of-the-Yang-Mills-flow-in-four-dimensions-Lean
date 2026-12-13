import YangMillsUniqueness.Analysis.UniformLocalCurvature
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Actual restricted L2 classes and common local covers

The norm formulations below refer to constructed elements of the L2
space on each ball. Two continuous curvature paths receive one common
finite cover by applying compact-family smallness to the union of their
compact images.
-/

namespace YangMillsUniqueness.UniformLocalCurvature

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Topology

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
variable {μ : Measure X}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The actual spatial L2 class obtained by restriction to a measurable domain. -/
def restriction (q : Lp V 2 μ) (s : Set X) : Lp V 2 (μ.restrict s) :=
  ((Lp.memLp q).restrict s).toLp q

theorem restriction_ae (q : Lp V 2 μ) (s : Set X) :
    restriction q s =ᵐ[μ.restrict s] q := MemLp.coeFn_toLp _

theorem enorm_restriction (q : Lp V 2 μ) (s : Set X) :
    ‖restriction q s‖ₑ = eLpNorm q 2 (μ.restrict s) :=
  Lp.enorm_toLp _

theorem norm_restriction_lt {q : Lp V 2 μ} {s : Set X} {ε : ℝ} (hε : 0 < ε)
    (h : eLpNorm q 2 (μ.restrict s) < ENNReal.ofReal ε) :
    ‖restriction q s‖ < ε := by
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  simpa only [ofReal_norm, enorm_restriction] using h

section Metric
variable [MetricSpace X] [OpensMeasurableSpace X] [NullSingletonClass μ] [μ.OuterRegular]

/-- Compact L2 families admit a finite cover with a uniform bound on actual restricted L2 norms. -/
theorem compact_finite_norm_cover {Q : Set (Lp V 2 μ)} (hQ : IsCompact Q)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ centers : Finset X,
      (∀ x ∈ centers, x ∈ K) ∧ K ⊆ ⋃ x ∈ centers, ball x r ∧
      ∀ x ∈ centers, ∀ q ∈ Q, ‖restriction q (ball x (2 * r))‖ < ε := by
  obtain ⟨r, hr, centers, hs, hcover, hbound⟩ := compact_finite_small_ball_cover hQ hK hε
  exact ⟨r, hr, centers, hs, hcover,
    fun x hx q hq => norm_restriction_lt hε (hbound x hx q hq)⟩

/-- A continuous compact-time path has a common finite spatial cover in actual local L2 norms. -/
theorem interval_finite_norm_cover {T : ℝ}
    (F : C(Icc (0 : ℝ) T, Lp V 2 μ)) {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ centers : Finset X,
      (∀ x ∈ centers, x ∈ K) ∧ K ⊆ ⋃ x ∈ centers, ball x r ∧
      ∀ x ∈ centers, ∀ t : Icc (0 : ℝ) T,
        ‖restriction (F t) (ball x (2 * r))‖ < ε := by
  have hQ : IsCompact (Set.range F) := isCompact_range F.continuous
  obtain ⟨r, hr, centers, hs, hcover, hbound⟩ := compact_finite_norm_cover hQ hK hε
  exact ⟨r, hr, centers, hs, hcover, fun x hx t => hbound x hx (F t) ⟨t, rfl⟩⟩

/-- Two continuous L2 paths share one finite spatial cover; no separate local bound is assumed. -/
theorem two_paths_finite_norm_cover {P : Type*} [TopologicalSpace P]
    {T : Set P} (hT : IsCompact T) {F H : P → Lp V 2 μ}
    (hF : ContinuousOn F T) (hH : ContinuousOn H T)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ centers : Finset X,
      (∀ x ∈ centers, x ∈ K) ∧ K ⊆ ⋃ x ∈ centers, ball x r ∧
      ∀ x ∈ centers, ∀ t ∈ T,
        ‖restriction (F t) (ball x (2 * r))‖ < ε ∧
        ‖restriction (H t) (ball x (2 * r))‖ < ε := by
  have hQ := (hT.image_of_continuousOn hF).union (hT.image_of_continuousOn hH)
  obtain ⟨r, hr, centers, hs, hcover, hbound⟩ := compact_finite_norm_cover hQ hK hε
  refine ⟨r, hr, centers, hs, hcover, fun x hx t ht => ?_⟩
  exact ⟨hbound x hx (F t) (Or.inl ⟨t, ht, rfl⟩),
    hbound x hx (H t) (Or.inr ⟨t, ht, rfl⟩)⟩

end Metric

/-- The compact-time cover applies in particular to genuine Euclidean four-dimensional volume. -/
theorem euclidean_four_interval_cover {T : ℝ}
    (F : C(Icc (0 : ℝ) T, Lp V 2 (volume : Measure (EuclideanSpace ℝ (Fin 4)))))
    {K : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ centers : Finset (EuclideanSpace ℝ (Fin 4)),
      (∀ x ∈ centers, x ∈ K) ∧ K ⊆ ⋃ x ∈ centers, ball x r ∧
      ∀ x ∈ centers, ∀ t : Icc (0 : ℝ) T,
        ‖restriction (F t) (ball x (2 * r))‖ < ε :=
  interval_finite_norm_cover F hK hε

end
end YangMillsUniqueness.UniformLocalCurvature
