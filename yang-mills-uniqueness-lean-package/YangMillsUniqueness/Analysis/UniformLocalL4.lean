import YangMillsUniqueness.Analysis.UniformLocalCurvature
import YangMillsUniqueness.Spatial.WeakCoulombAlignment

/-! Compact families in actual L4 have uniformly small local L4 norms.
The finite-net and genuine uniform-integrability argument is proved at
the critical exponent four. No local smallness assumption is supplied. -/

namespace YangMillsUniqueness.UniformLocalL4
noncomputable section
open MeasureTheory Set Metric Spatial.WeakCoulombAlignment
open scoped ENNReal Topology
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] {μ : Measure X}
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem restricted_eLpNorm_le (q g : Lp V 4 μ) (s : Set X) :
    eLpNorm q 4 (μ.restrict s) ≤ edist q g + eLpNorm g 4 (μ.restrict s) := by
  calc
    eLpNorm q 4 (μ.restrict s) =
        eLpNorm ((fun x => q x - g x) + fun x => g x) 4 (μ.restrict s) := by
      congr 1
      funext x
      simp
    _ ≤ eLpNorm (fun x => q x - g x) 4 (μ.restrict s) +
        eLpNorm g 4 (μ.restrict s) := eLpNorm_add_le (f := fun x => q x - g x) (g := fun x => g x) (by norm_num)
    _ ≤ edist q g + eLpNorm g 4 (μ.restrict s) := by
      rw [Lp.edist_def]
      exact add_le_add (eLpNorm_mono_measure (fun x => q x - g x) Measure.restrict_le_self) le_rfl

theorem compact_uniform_absolute_continuity {K : Set (Lp V 4 μ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, ∀ s : Set X, MeasurableSet s →
      μ s ≤ ENNReal.ofReal δ → eLpNorm q 4 (μ.restrict s) < ENNReal.ofReal ε := by
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (ε / 3) (by positivity)
  let : Fintype t := ht.fintype
  have hui : UnifIntegrable (fun g : t => (g.1 : X → V)) 4 μ :=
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
  have hgsmall : eLpNorm g 4 (μ.restrict s) ≤ ENNReal.ofReal (ε / 3) := by
    exact hδbound ⟨g, hgt⟩ s hμδ
  have hdist : edist q g < ENNReal.ofReal (ε / 3) := by
    rw [Lp.edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hqg
  calc
    eLpNorm q 4 (μ.restrict s) ≤ edist q g + eLpNorm g 4 (μ.restrict s) :=
      restricted_eLpNorm_le q g s
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
      add_le_add hdist.le hgsmall
    _ = ENNReal.ofReal (ε / 3 + ε / 3) := by rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith)

theorem compact_uniform_small_ball {K : Set (Lp V 4 (volume : Measure Domain))} (hK : IsCompact K)
    (x : Domain) {ε : ℝ} (hε : 0<ε) : ∃ R : ℝ,0<R ∧ ∀ q∈K,
      eLpNorm q 4 (volume.restrict (ball x R))<ENNReal.ofReal ε := by
  obtain ⟨δ,hδ,hbound⟩ := compact_uniform_absolute_continuity hK hε
  obtain ⟨R,hR,hμR⟩ := UniformLocalCurvature.exists_small_measure_ball (μ := (volume : Measure Domain)) x
    (ENNReal.ofReal_pos.mpr hδ)
  exact ⟨R,hR,fun q hq => hbound q hq (ball x R) measurableSet_ball hμR.le⟩

theorem continuousOn_uniform_small_ball {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {F : P → Lp V 4 (volume : Measure Domain)} (hF : ContinuousOn F K) (x : Domain) {ε : ℝ} (hε : 0<ε) :
    ∃ R : ℝ,0<R ∧ ∀ t∈K,eLpNorm (F t) 4 (volume.restrict (ball x R))<ENNReal.ofReal ε := by
  obtain ⟨R,hR,hbound⟩ := compact_uniform_small_ball (hK.image_of_continuousOn hF) x hε
  exact ⟨R,hR,fun t ht => hbound (F t) ⟨t,ht,rfl⟩⟩

end
end YangMillsUniqueness.UniformLocalL4
