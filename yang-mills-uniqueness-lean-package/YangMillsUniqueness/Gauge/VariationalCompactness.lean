import YangMillsUniqueness.Gauge.VariationalGauge
import YangMillsUniqueness.Spatial.BallRellich
import YangMillsUniqueness.Spatial.WeakGradientLimit

/-!
# Compact sublevels of the actual gauge energy

The gauge values converge strongly in L2 by the proved ball Rellich
theorem. The residuals admit a weak Hilbert limit, and the fixed-connection
product is strongly continuous. Their difference is therefore the actual
weak derivative of the limiting gauge. This proves closedness and
compactness of each energy sublevel, without assuming a limiting PDE.
-/

namespace YangMillsUniqueness.Gauge.VariationalGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable {rank : ℕ} {c : Domain} {r : ℝ} {G : Set (MatrixFiber rank)}
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1)

def sublevel (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (R : ℝ) :
    Set (Value c r G) :=
  {S | ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
    WeakGradient (ball c r) S.val D ∧ ‖residual horth A S D‖ ≤ R}

/-- The residual's weak limit yields the derivative identity, rather than
requiring a gradient convergence hypothesis in the sublevel definition. -/
theorem isClosed_sublevel (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R : ℝ) : IsClosed (sublevel horth A R) := by
  apply isSeqClosed_iff_isClosed.mp
  intro S S₀ hmem hS
  choose D hD hbound using hmem
  obtain ⟨R₀, hR₀, l, hl, hlf, hweak⟩ :=
    HilbertWeakCompactness.exists_weak_limit_refinement
      (f := (atTop : Filter ℕ)) (Eventually.of_forall hbound)
  letI : NeBot l := hl
  have hB : Tendsto (fun n => connectionProduct horth A (S n)) l
      (𝓝 (connectionProduct horth A S₀)) :=
    ((continuous_connectionProduct horth A).continuousAt.tendsto.comp hS).mono_left hlf
  let D₀ := R₀ - connectionProduct horth A S₀
  have hDw : ∀ z : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      Tendsto (fun n => inner ℝ (D n) z) l (𝓝 (inner ℝ D₀ z)) := by
    intro z
    have hb : Tendsto (fun n => inner ℝ (connectionProduct horth A (S n)) z) l
        (𝓝 (inner ℝ (connectionProduct horth A S₀) z)) :=
      hB.inner tendsto_const_nhds
    have he (n : ℕ) : residual horth A (S n) (D n) - connectionProduct horth A (S n) =
        D n := by simp only [residual, add_sub_cancel_right]
    simpa only [← inner_sub_left, he] using (hweak z).sub hb
  have hv : Tendsto (fun n => (S n).val) l (𝓝 S₀.val) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hS).mono_left hlf
  refine ⟨D₀, WeakGradientLimit.weakGradient_of_strong_weak (ball c r)
    ((Eventually.of_forall hD).filter_mono hlf) hv hDw, ?_⟩
  simpa only [residual, D₀, sub_add_cancel] using hR₀

/-- Compact targets and a positive-radius ball give actual compact
energy sublevels in the strong L2 topology of target-valued gauges. -/
theorem isCompact_sublevel (hr : 0 < r) (hG : IsCompact G)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (R : ℝ) :
    IsCompact (sublevel horth A R) := by
  let T := Subtype.val '' sublevel horth A R
  have ht : ∀ q ∈ T, ∀ᵐ x ∂domainMeasure (ball c r), q x ∈ G := by
    rintro q ⟨S, _hS, rfl⟩
    exact S.property
  have hd : ∀ q ∈ T, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      WeakGradient (ball c r) q D ∧ ‖D‖ ≤ R + ‖A‖ := by
    rintro q ⟨S, hS, rfl⟩
    obtain ⟨D, hD, hb⟩ := hS
    exact ⟨D, hD, (gradient_norm_le_residual horth A S D).trans (add_le_add_left hb _)⟩
  have hc := (BallRellich.compact_target_closure c hr hG T ht hd).1
  have hclosed : IsClosed T :=
    (ClosedTargetLimit.isClosed_ae_mem hG.isClosed).isClosedEmbedding_subtypeVal.isClosedMap
      _ (isClosed_sublevel horth A R)
  exact Subtype.isCompact_iff.mpr (hc.of_isClosed_subset hclosed subset_closure)

end
end YangMillsUniqueness.Gauge.VariationalGauge
