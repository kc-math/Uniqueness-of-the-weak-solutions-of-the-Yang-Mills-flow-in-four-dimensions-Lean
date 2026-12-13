import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic

/-!
# Uniform local L2 smallness of compact families

Compactness in the actual spatial L2 norm supplies uniform absolute
continuity of the restricted L2 norms. For an atomless outer regular
metric measure, this gives a single small-ball radius on every compact
spatial set. No uniform local energy hypothesis is imposed.
-/

namespace YangMillsUniqueness.UniformLocalCurvature

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Topology

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
variable {μ : Measure X}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Restriction cannot magnify the L2 distance between two actual L2 classes. -/
theorem restricted_eLpNorm_le (q g : Lp V 2 μ) (s : Set X) :
    eLpNorm q 2 (μ.restrict s) ≤ edist q g + eLpNorm g 2 (μ.restrict s) := by
  calc
    eLpNorm q 2 (μ.restrict s) =
        eLpNorm ((fun x => q x - g x) + fun x => g x) 2 (μ.restrict s) := by
      congr 1
      funext x
      simp
    _ ≤ eLpNorm (fun x => q x - g x) 2 (μ.restrict s) +
        eLpNorm g 2 (μ.restrict s) := eLpNorm_add_le (f := fun x => q x - g x) (g := fun x => g x) (by norm_num)
    _ ≤ edist q g + eLpNorm g 2 (μ.restrict s) := by
      rw [Lp.edist_def]
      exact add_le_add (eLpNorm_mono_measure (fun x => q x - g x) Measure.restrict_le_self) le_rfl

/-- Every compact set in actual L2 has uniformly absolutely continuous local L2 norms. -/
theorem compact_uniform_absolute_continuity {K : Set (Lp V 2 μ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, ∀ s : Set X, MeasurableSet s →
      μ s ≤ ENNReal.ofReal δ → eLpNorm q 2 (μ.restrict s) < ENNReal.ofReal ε := by
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (ε / 3) (by positivity)
  let : Fintype t := ht.fintype
  have hui : UnifIntegrable (fun g : t => (g.1 : X → V)) 2 μ :=
    unifIntegrable_finite (by norm_num) (by norm_num) (fun g => Lp.memLp g.1)
  obtain ⟨δ, hδ, hδbound⟩ := (unifIntegrable_iff.mp hui)
    (ENNReal.ofReal (ε / 3)) (by positivity)
  let δr : ℝ≥0∞ := min δ 1
  have hδr : 0 < δr := lt_min hδ (by norm_num)
  have hδfin : δr ≠ ∞ := ne_of_lt ((min_le_right δ 1).trans_lt (by norm_num))
  refine ⟨δr.toReal, ENNReal.toReal_pos hδr.ne' hδfin, fun q hq s _hs hμs => ?_⟩
  have hμδ : μ s ≤ δ := hμs.trans (by
    rw [ENNReal.ofReal_toReal hδfin]
    exact min_le_left _ _)
  obtain ⟨g, hgt, hqg⟩ := mem_iUnion₂.mp (hcover hq)
  have hgsmall : eLpNorm g 2 (μ.restrict s) ≤ ENNReal.ofReal (ε / 3) := by
    exact hδbound ⟨g, hgt⟩ s hμδ
  have hdist : edist q g < ENNReal.ofReal (ε / 3) := by
    rw [Lp.edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hqg
  calc
    eLpNorm q 2 (μ.restrict s) ≤ edist q g + eLpNorm g 2 (μ.restrict s) :=
      restricted_eLpNorm_le q g s
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
      add_le_add hdist.le hgsmall
    _ = ENNReal.ofReal (ε / 3 + ε / 3) := by rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith)

/-- A continuous path on a compact parameter set supplies genuine uniform absolute continuity. -/
theorem continuousOn_uniform_absolute_continuity {P : Type*} [TopologicalSpace P]
    {T : Set P} (hT : IsCompact T) {F : P → Lp V 2 μ} (hF : ContinuousOn F T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ T, ∀ s : Set X, MeasurableSet s →
      μ s ≤ ENNReal.ofReal δ → eLpNorm (F t) 2 (μ.restrict s) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hbound⟩ := compact_uniform_absolute_continuity
    (hT.image_of_continuousOn hF) hε
  exact ⟨δ, hδ, fun t ht => hbound (F t) ⟨t, ht, rfl⟩⟩

section Metric
variable [MetricSpace X]

/-- Atomlessness and outer regularity produce genuinely small metric balls. -/
theorem exists_small_measure_ball [NullSingletonClass μ] [μ.OuterRegular] (x : X)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧ μ (ball x r) < δ := by
  obtain ⟨U, hxU, hU, hμU⟩ := ({x} : Set X).exists_isOpen_lt_of_lt (μ := μ) δ
    (by simpa using hδ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x (hxU (by simp))
  exact ⟨r, hr, (measure_mono hball).trans_lt hμU⟩

variable [OpensMeasurableSpace X]

/-- A compact L2 family has one small-ball radius on a compact spatial set.

The geometric input is only the small-measure-ball property. In particular,
the premise does not mention the L2 family or its local energy.
-/
theorem compact_uniform_small_balls_of_measure {Q : Set (Lp V 2 μ)}
    (hQ : IsCompact Q) {K : Set X} (hK : IsCompact K)
    (hballs : ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ r : ℝ, 0 < r ∧ μ (ball x r) ≤ ENNReal.ofReal δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ q ∈ Q,
      eLpNorm q 2 (μ.restrict (ball x r)) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hbound⟩ := compact_uniform_absolute_continuity hQ hε
  choose radii hradii hmeasure using fun x => hballs x δ hδ
  have hcover : K ⊆ ⋃ x : X, ball x (radii x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_ball_self (hradii x)⟩
  obtain ⟨r, hr, hsub⟩ := lebesgue_number_lemma_of_metric hK
    (fun x : X => isOpen_ball (x := x) (ε := radii x)) hcover
  refine ⟨r, hr, fun x hx q hq => ?_⟩
  obtain ⟨y, hy⟩ := hsub x hx
  exact (eLpNorm_mono_measure q (Measure.restrict_mono_set μ hy)).trans_lt
    (hbound q hq (ball y (radii y)) measurableSet_ball (hmeasure y))

/-- The small-ball property is automatic for atomless outer regular metric measures. -/
theorem compact_uniform_small_balls [NullSingletonClass μ] [μ.OuterRegular]
    {Q : Set (Lp V 2 μ)} (hQ : IsCompact Q) {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ q ∈ Q,
      eLpNorm q 2 (μ.restrict (ball x r)) < ENNReal.ofReal ε := by
  apply compact_uniform_small_balls_of_measure hQ hK ?_ hε
  intro x δ hδ
  obtain ⟨r, hr, hμr⟩ := exists_small_measure_ball (μ := μ) x
    (ENNReal.ofReal_pos.mpr hδ)
  exact ⟨r, hr, hμr.le⟩

/-- A continuous compact-parameter L2 path has uniformly small local L2 norms. -/
theorem continuousOn_uniform_small_balls [NullSingletonClass μ] [μ.OuterRegular]
    {P : Type*} [TopologicalSpace P] {T : Set P} (hT : IsCompact T)
    {F : P → Lp V 2 μ} (hF : ContinuousOn F T)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ t ∈ T,
      eLpNorm (F t) 2 (μ.restrict (ball x r)) < ENNReal.ofReal ε := by
  obtain ⟨r, hr, hbound⟩ := compact_uniform_small_balls
    (hT.image_of_continuousOn hF) hK hε
  exact ⟨r, hr, fun x hx t ht => hbound x hx (F t) ⟨t, ht, rfl⟩⟩

/-- A finite cover whose doubled balls have uniformly small L2 norm for a compact L2 family. -/
theorem compact_finite_small_ball_cover [NullSingletonClass μ] [μ.OuterRegular]
    {Q : Set (Lp V 2 μ)} (hQ : IsCompact Q)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ centers : Finset X,
      (∀ x ∈ centers, x ∈ K) ∧ K ⊆ ⋃ x ∈ centers, ball x r ∧
      ∀ x ∈ centers, ∀ q ∈ Q,
        eLpNorm q 2 (μ.restrict (ball x (2 * r))) < ENNReal.ofReal ε := by
  classical
  obtain ⟨R, hR, hbound⟩ := compact_uniform_small_balls hQ hK hε
  have hcover : K ⊆ ⋃ x : K, ball x.1 (R / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K => ball x.1 (R / 2)) (fun _ => isOpen_ball) hcover
  refine ⟨R / 2, by positivity, s.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  · intro x hx
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨y.1, Finset.mem_image.mpr ⟨y, hys, rfl⟩, hxy⟩
  · intro x hx q hq
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    have h2 : 2 * (R / 2) = R := by ring
    rw [h2]
    exact hbound y.1 y.2 q hq

/-- A finite cover whose doubled balls have uniformly small L2 norm for the whole path. -/
theorem continuousOn_finite_small_ball_cover [NullSingletonClass μ] [μ.OuterRegular]
    {P : Type*} [TopologicalSpace P] {T : Set P} (hT : IsCompact T)
    {F : P → Lp V 2 μ} (hF : ContinuousOn F T)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ centers : Finset X,
      (∀ x ∈ centers, x ∈ K) ∧ K ⊆ ⋃ x ∈ centers, ball x r ∧
      ∀ x ∈ centers, ∀ t ∈ T,
        eLpNorm (F t) 2 (μ.restrict (ball x (2 * r))) < ENNReal.ofReal ε := by
  obtain ⟨r, hr, s, hs, hcover, hbound⟩ := compact_finite_small_ball_cover
    (hT.image_of_continuousOn hF) hK hε
  exact ⟨r, hr, s, hs, hcover, fun x hx t ht => hbound x hx (F t) ⟨t, ht, rfl⟩⟩

end Metric

end
end YangMillsUniqueness.UniformLocalCurvature
