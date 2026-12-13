import YangMillsUniqueness.Spatial.SmallCoulombClosure
import YangMillsUniqueness.Spatial.CanonicalCoulombLimit

/-!
# H1 regularity of the same canonical transformed connection

The constructed strong small-Coulomb limit is identified with the earlier
canonical weak connection along the retained weak cluster filter. Thus
the new regularity belongs to the same gauge and spatial derivative,
rather than a newly selected gauge or an unrelated limiting connection.
-/

namespace YangMillsUniqueness.Spatial.CanonicalSmallCoulombLimit

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature CoulombBallSobolev SmallCoulombClosure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem exists_same_representative (hr : 0 < r)
    (R : ℕ → Representative (rank := rank) c r) {ρ : ℝ}
    (hb : ∀ n, ‖(R n).four‖ ≤ ρ) (hρ : 8*criticalConstant*ρ ≤ 1)
    (F₀ : Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : Tendsto (fun n => (R n).curvature) atTop (𝓝 F₀))
    (S : ℕ → OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r)))
    (S₀ : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r)))
    (A : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (A₀ D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hS : Tendsto S atTop (𝓝 S₀)) (hA : Tendsto A atTop (𝓝 A₀))
    (hD₀ : WeakGradient (ball c r) S₀.val D₀)
    (hnode : ∀ n, WeakGradient (ball c r) (S n).val
      (fun x => GaugeGradientBound.firstOrder ((S n).val x) (A n x) ((R n).two x))) :
    ∃ R₀ : Representative (rank := rank) c r,
      R₀.two = OrthogonalConnectionTransform.gauged S₀ A₀ D₀ ∧
      ‖R₀.four‖ ≤ ρ ∧ R₀.curvature = F₀ ∧
      Tendsto (fun n => (R n).two) atTop (𝓝 R₀.two) ∧
      Tendsto (fun n => (R n).tensor) atTop (𝓝 R₀.tensor) ∧
      Tendsto (fun n => (R n).four) atTop (𝓝 R₀.four) ∧
      Tendsto (fun n => (R n).graph) atTop (𝓝 R₀.graph) := by
  obtain ⟨R₀, hb₀, hF₀, hu, hgrad, hfour, hgraph⟩ := exists_limit_of_curvature hr R hb hρ F₀ hF
  have hAb : ∀ᶠ n in atTop, ‖A n‖ ≤ ‖A₀‖+1 :=
    (hA.norm.eventually_lt_const (lt_add_one _)).mono (fun _ hn => hn.le)
  let J := FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) (domainMeasure (ball c r))
  have hRb (n : ℕ) : ‖(R n).two‖ ≤ ‖J‖*ρ := by
    rw [← (R n).fourToTwo]
    exact (J.le_opNorm (R n).four).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg J))
  obtain ⟨_hC, _hb, f, hf, hle, hw⟩ :=
    CanonicalCoulombLimit.is_coulomb_of_bounded_nodes (ball c r) isOpen_ball S₀
      (S := fun n => (S n).val) (A := A) (a := fun n => (R n).two)
      (fun n => (S n).property) (Eventually.of_forall hnode)
      (Eventually.of_forall fun n => WeakCoulombSubtraction.weakNormalCoulomb_congr
        (R n).coulomb (R n).two_ae.symm)
      (continuous_subtype_val.tendsto S₀ |>.comp hS) hD₀ hAb
      (Eventually.of_forall hRb) (fun Z => hA.inner (tendsto_const_nhds (x := Z)))
  letI : NeBot f := hf
  have he : R₀.two = OrthogonalConnectionTransform.gauged S₀ A₀ D₀ := by
    apply ext_inner_right ℝ
    intro Z
    exact tendsto_nhds_unique ((hu.inner (tendsto_const_nhds (x := Z))).mono_left hle) (hw Z)
  exact ⟨R₀, he, hb₀, hF₀, hu, hgrad, hfour, hgraph⟩

end
end YangMillsUniqueness.Spatial.CanonicalSmallCoulombLimit
