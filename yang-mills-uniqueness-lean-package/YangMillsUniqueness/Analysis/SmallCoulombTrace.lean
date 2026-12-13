import YangMillsUniqueness.Analysis.DiscreteSmallCoulombPath

/-!
# Prescribed strong initial H1 and critical traces

An equality of actual L2 values identifies the distributional gradients
and critical representatives. Consequently the constructed continuous
graph path attains any prescribed initial Sobolev connection satisfying
the same literal spatial gauge equation. Pointwise identification is
upgraded to a genuine right-hand strong trace, including the derivatives.
-/

namespace YangMillsUniqueness.SmallCoulombTrace

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature CoulombBallSobolev SmallCoulombClosure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem values_eq_of_two_eq (A B : Representative (rank := rank) c r) (he : A.two = B.two) :
    A.values = B.values := by
  funext i
  have hA : WeakSobolevClosed.coefficientProjection (ball c r) i A.two = A.values i :=
    HilbertArrayLp.project_assemble _ 2 A.values i
  have hB : WeakSobolevClosed.coefficientProjection (ball c r) i B.two = B.values i :=
    HilbertArrayLp.project_assemble _ 2 B.values i
  rw [← hA, he, hB]

theorem gradient_eq_of_two_eq (A B : Representative (rank := rank) c r) (he : A.two = B.two) :
    A.gradient = B.gradient := by
  have hq := values_eq_of_two_eq A B he
  funext i
  have hw : WeakGradient (ball c r) (A.values i) (B.gradient i) := by
    rw [hq]
    exact B.weak_gradient i
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball (A.values i)
    (A.gradient i) (B.gradient i) (A.weak_gradient i) hw

theorem four_eq_of_two_eq (A B : Representative (rank := rank) c r) (he : A.two = B.two) :
    A.four = B.four := by
  have hq := values_eq_of_two_eq A B he
  apply Lp.ext
  exact A.four_ae.trans (by rw [hq]; exact B.four_ae.symm)

theorem graph_eq_of_two_eq (A B : Representative (rank := rank) c r) (he : A.two = B.two) :
    A.graph = B.graph := by
  have hd := gradient_eq_of_two_eq A B he
  change WithLp.toLp 2 (A.two, gradientTensor A.gradient) = WithLp.toLp 2 (B.two, gradientTensor B.gradient)
  rw [he, hd]

theorem canonical_eq_of_weak_relation
    (S : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r)))
    (A D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R₀ : Representative (rank := rank) c r) (hD : WeakGradient (ball c r) S.val D)
    (hinit : WeakGradient (ball c r) S.val
      (fun x => GaugeGradientBound.firstOrder (S.val x) (A x) (R₀.two x))) :
    OrthogonalConnectionTransform.gauged S A D = R₀.two := by
  have hw : WeakGradient (ball c r) S.val (OrthogonalFirstOrderLimit.firstOrder S A R₀.two) :=
    SmoothWeakGradient.weakGradient_congr hinit (EventuallyEq.refl _ _)
      (OrthogonalFirstOrderLimit.firstOrder_ae S A R₀.two).symm
  have he := LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball S.val D
    (OrthogonalFirstOrderLimit.firstOrder S A R₀.two) hD hw
  rw [he, OrthogonalConnectionTransform.gauged_firstOrder]

/-- The actual right-hand initial trace is in the full H1 graph and L4
norms. The initial connection has only its genuine spatial gauge relation;
neither strong trace is an input. -/
theorem strong_initial_trace {T : ℝ} (hT : 0 < T)
    (R : Icc (0 : ℝ) T → Representative (rank := rank) c r)
    (hgraph : Continuous (fun t => (R t).graph)) (hfour : Continuous (fun t => (R t).four))
    (S₀ : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r)))
    (A₀ D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (R₀ : Representative (rank := rank) c r)
    (he : (R ⟨0, by constructor <;> linarith⟩).two = OrthogonalConnectionTransform.gauged S₀ A₀ D₀)
    (hD : WeakGradient (ball c r) S₀.val D₀)
    (hinit : WeakGradient (ball c r) S₀.val
      (fun x => GaugeGradientBound.firstOrder (S₀.val x) (A₀ x) (R₀.two x))) :
    Tendsto (fun t => (R t).graph) (𝓝[{t : Icc (0 : ℝ) T | 0 < (t : ℝ)}] ⟨0, by constructor <;> linarith⟩)
      (𝓝 R₀.graph) ∧
    Tendsto (fun t => (R t).four) (𝓝[{t : Icc (0 : ℝ) T | 0 < (t : ℝ)}] ⟨0, by constructor <;> linarith⟩)
      (𝓝 R₀.four) := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, by constructor <;> linarith⟩
  have htwo : (R t₀).two = R₀.two := he.trans (canonical_eq_of_weak_relation S₀ A₀ D₀ R₀ hD hinit)
  have hg := (hgraph.tendsto t₀).mono_left
    (show 𝓝[{t : Icc (0 : ℝ) T | 0 < (t : ℝ)}] t₀ ≤ 𝓝 t₀ from inf_le_left)
  have hf := (hfour.tendsto t₀).mono_left
    (show 𝓝[{t : Icc (0 : ℝ) T | 0 < (t : ℝ)}] t₀ ≤ 𝓝 t₀ from inf_le_left)
  rw [graph_eq_of_two_eq (R t₀) R₀ htwo] at hg
  rw [four_eq_of_two_eq (R t₀) R₀ htwo] at hf
  exact ⟨hg, hf⟩

end
end YangMillsUniqueness.SmallCoulombTrace
