import YangMillsUniqueness.Spatial.CanonicalSmallCoulombLimit

/-!
# Construction of the continuous H1/L4 canonical Coulomb path

Actual node curvature limits construct Sobolev representatives of the
same canonical transformed connection at every parameter. The nonlinear
difference estimate then proves strong graph and critical continuity.
No regularity or strong initial trace of the target connection is assumed.
The small regular node representatives remain explicit construction data.
-/

namespace YangMillsUniqueness.SmallCoulombPath

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature CoulombBallSobolev SmallCoulombClosure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem continuous_from_curvature {X : Type*} [TopologicalSpace X] (hr : 0 < r)
    (R : X → Representative (rank := rank) c r) {ρ : ℝ}
    (hb : ∀ t, ‖(R t).four‖ ≤ ρ) (hρ : 8*criticalConstant*ρ ≤ 1)
    (hF : Continuous (fun t => (R t).curvature)) :
    Continuous (fun t => (R t).two) ∧ Continuous (fun t => (R t).tensor) ∧
      Continuous (fun t => (R t).four) ∧ Continuous (fun t => (R t).graph) := by
  have ht (t : X) := Representative.tendsto_of_curvature hr R (R t)
    (Eventually.of_forall fun s => pairwise_small hρ (hb s) (hb t)) (hF.tendsto t)
  exact ⟨continuous_iff_continuousAt.mpr (fun t => (ht t).1),
    continuous_iff_continuousAt.mpr (fun t => (ht t).2.1),
    continuous_iff_continuousAt.mpr (fun t => (ht t).2.2.1),
    continuous_iff_continuousAt.mpr (fun t => (ht t).2.2.2)⟩

/-- Convergence of actual selected nodes and their curvatures constructs
a strongly continuous Sobolev connection for the same gauge and derivative. -/
theorem exists_continuous_graph {X : Type*} [TopologicalSpace X] (hr : 0 < r)
    (Q : C(X, OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r))))
    (A : C(X, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
    (D : X → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : ∀ t, WeakGradient (ball c r) (Q t).val (D t))
    (F : C(X, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
    (Rnode : X → ℕ → Representative (rank := rank) c r)
    (Snode : X → ℕ → OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r)))
    (Anode : X → ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    {ρ : ℝ} (hb : ∀ t n, ‖(Rnode t n).four‖ ≤ ρ) (hρ : 8*criticalConstant*ρ ≤ 1)
    (hS : ∀ t, Tendsto (Snode t) atTop (𝓝 (Q t)))
    (hA : ∀ t, Tendsto (Anode t) atTop (𝓝 (A t)))
    (hF : ∀ t, Tendsto (fun n => (Rnode t n).curvature) atTop (𝓝 (F t)))
    (hnode : ∀ t n, WeakGradient (ball c r) (Snode t n).val
      (fun x => GaugeGradientBound.firstOrder ((Snode t n).val x) (Anode t n x) ((Rnode t n).two x))) :
    ∃ R : X → Representative (rank := rank) c r,
      (∀ t, (R t).two = OrthogonalConnectionTransform.gauged (Q t) (A t) (D t)) ∧
      (∀ t, ‖(R t).four‖ ≤ ρ) ∧ (∀ t, (R t).curvature = F t) ∧
      Continuous (fun t => (R t).two) ∧ Continuous (fun t => (R t).tensor) ∧
      Continuous (fun t => (R t).four) ∧ Continuous (fun t => (R t).graph) ∧
      Continuous D := by
  have hex (t : X) := CanonicalSmallCoulombLimit.exists_same_representative hr
    (Rnode t) (hb t) hρ (F t) (hF t) (Snode t) (Q t) (Anode t) (A t) (D t) (hS t) (hA t) (hD t) (hnode t)
  choose R he hb₀ hF₀ _htwo _htensor _hfour _hgraph using hex
  have hFc : Continuous (fun t => (R t).curvature) := by
    simpa only [hF₀] using F.continuous
  obtain ⟨hc, hg, h4, hgraph⟩ := continuous_from_curvature hr R hb₀ hρ hFc
  have hDc : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hq : Tendsto Q (𝓝 t) (𝓝 (Q t)) := Q.continuous.tendsto t
    have ha : Tendsto A (𝓝 t) (𝓝 (A t)) := A.continuous.tendsto t
    have hb' := hc.tendsto t
    have hl := OrthogonalCoefficientLimit.tendsto_action
      ((OrthogonalCoefficientAction.continuous_transpose.tendsto (Q t)).comp hq)
      (tendsto_const_nhds (x := OrthogonalFirstOrderLimit.one)) hb'
    have hr' := OrthogonalCoefficientLimit.tendsto_action
      (tendsto_const_nhds (x := OrthogonalFirstOrderLimit.one)) hq ha
    have hid (s : X) : OrthogonalFirstOrderLimit.firstOrder (Q s) (A s) (R s).two = D s := by
      rw [he s, OrthogonalConnectionTransform.firstOrder_gauged]
    have hh := hl.sub hr'
    change Tendsto (fun s => OrthogonalFirstOrderLimit.firstOrder (Q s) (A s) (R s).two)
      (𝓝 t) (𝓝 (OrthogonalFirstOrderLimit.firstOrder (Q t) (A t) (R t).two)) at hh
    simpa only [hid, ContinuousAt] using hh
  exact ⟨R, he, hb₀, hF₀, hc, hg, h4, hgraph, hDc⟩

end
end YangMillsUniqueness.SmallCoulombPath
