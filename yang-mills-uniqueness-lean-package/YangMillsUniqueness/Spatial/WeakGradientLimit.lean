import YangMillsUniqueness.Spatial.WeakSobolevClosed
import YangMillsUniqueness.Analysis.WeakTimeDerivative
import Mathlib.Topology.Sequences

/-!
# Spatial weak gradients under strong value limits

The distributional derivative identity is preserved when the matrix field
converges strongly in L2 and its coefficient gradient converges weakly in
L2. The weak convergence is the actual Hilbert inner-product convergence,
and every compact smooth scalar test is passed through the constructed
bounded linear test maps. No derivative identity of the limit is assumed.

Banach--Alaoglu and Riesz then construct a bounded gradient for a strong
limit, retaining its nontrivial limiting filter and all weak pairings.
Consequently the set of fields with a weak gradient of norm at most M is
strongly closed in L2. The domain is a finite-volume Euclidean measurable
space restriction; no boundary regularity or domain extension is used.
-/

namespace YangMillsUniqueness.Spatial.WeakGradientLimit

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ} {ι : Type*} (U : Set Domain)
  [IsFiniteMeasure (domainMeasure U)]

/-- Strong L2 values and weak L2 gradients preserve every actual compact
smooth distributional test, along any nontrivial filter. -/
theorem weakGradient_of_strong_weak
    {f : Filter ι} [NeBot f]
    {q : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {q₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    (hgrad : ∀ᶠ n in f, WeakGradient U (q n) (D n))
    (hq : Tendsto q f (𝓝 q₀))
    (hD : ∀ z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (D n) z) f (𝓝 (inner ℝ D₀ z))) :
    WeakGradient U q₀ D₀ := by
  intro φ hφ hs hu i
  let τ : TestFunction U := ⟨φ, hφ, hs, hu⟩
  let J : Lp (MatrixFiber rank) 2 (domainMeasure U) →L[ℝ] MatrixFiber rank :=
    scalarTest U (fun x => testDerivative τ.fn x i) (testDerivative_memLp U τ i)
  let L : Lp (CoefficientFiber rank) 2 (domainMeasure U) →L[ℝ] MatrixFiber rank :=
    (scalarTest U τ.fn (test_memLp U τ)).comp (coefficientProjection U i)
  have hJ (v : Lp (MatrixFiber rank) 2 (domainMeasure U)) :
      J v = ∫ x, testDerivative φ x i • v x ∂domainMeasure U :=
    scalarTest_apply U _ _ v
  have hL (v : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
      L v = ∫ x, φ x • v x i ∂domainMeasure U := by
    rw [show L v = scalarTest U τ.fn (test_memLp U τ) (coefficientProjection U i v)
      from rfl, scalarTest_apply]
    apply integral_congr_ae
    filter_upwards [coefficientProjection_ae U i v] with x hx
    rw [hx]
  have heq : (fun n => L (D n)) =ᶠ[f] fun n => -J (q n) := by
    filter_upwards [hgrad] with n hn
    rw [hL, hJ]
    exact (neg_eq_iff_eq_neg.mpr (hn φ hφ hs hu i).2.2).symm
  have hstrong : Tendsto (fun n => L (D n)) f (𝓝 (-J q₀)) :=
    ((J.continuous.tendsto q₀).comp hq).neg.congr' heq.symm
  have hid : -J q₀ = L D₀ :=
    WeakTimeDerivative.image_eq_of_weak_and_strong L hD hstrong
  refine ⟨scalarTest_integrable U _ (testDerivative_memLp U τ i) q₀,
    test_gradient_integrable U τ i D₀, ?_⟩
  rw [← hJ, ← hL]
  exact neg_eq_iff_eq_neg.mp hid

/-- A uniform gradient bound produces an actual weak gradient of the strong
value limit. The constructed weak refinement is retained for later equations. -/
theorem exists_weakGradient_limit
    {f : Filter ι} [NeBot f]
    {q : ι → Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {q₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)} {M : ℝ}
    (hgrad : ∀ᶠ n in f, WeakGradient U (q n) (D n))
    (hbound : ∀ᶠ n in f, ‖D n‖ ≤ M)
    (hq : Tendsto q f (𝓝 q₀)) :
    ∃ D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U q₀ D₀ ∧ ‖D₀‖ ≤ M ∧ ∃ l : Filter ι,
        l.NeBot ∧ l ≤ f ∧
        ∀ z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
          Tendsto (fun n => inner ℝ (D n) z) l (𝓝 (inner ℝ D₀ z)) := by
  obtain ⟨D₀, hD₀, l, hl, hlf, hweak⟩ :=
    HilbertWeakCompactness.exists_weak_limit_refinement hbound
  letI : NeBot l := hl
  exact ⟨D₀, weakGradient_of_strong_weak U (hgrad.filter_mono hlf)
    (hq.mono_left hlf) hweak, hD₀, l, hl, hlf, hweak⟩

/-- The sequence specialization retains a nontrivial filter below atTop,
not an assumed or silently discarded gradient convergence. -/
theorem exists_weakGradient_limit_of_sequence
    (q : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    {q₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)} {M : ℝ}
    (hgrad : ∀ n, WeakGradient U (q n) (D n))
    (hbound : ∀ n, ‖D n‖ ≤ M)
    (hq : Tendsto q atTop (𝓝 q₀)) :
    ∃ D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U q₀ D₀ ∧ ‖D₀‖ ≤ M ∧ ∃ l : Filter ℕ,
        l.NeBot ∧ l ≤ atTop ∧
        ∀ z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
          Tendsto (fun n => inner ℝ (D n) z) l (𝓝 (inner ℝ D₀ z)) :=
  exists_weakGradient_limit U (Eventually.of_forall hgrad)
    (Eventually.of_forall hbound) hq

/-- The actual bounded-gradient value set is closed for the strong L2
topology. Gradient convergence is constructed, rather than included in
the set's closure hypotheses. -/
theorem isClosed_exists_weakGradient_norm_le (M : ℝ) :
    IsClosed {q : Lp (MatrixFiber rank) 2 (domainMeasure U) |
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        WeakGradient U q D ∧ ‖D‖ ≤ M} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hmem hq
  choose D hD hbound using hmem
  obtain ⟨D₀, hgrad, hb, _⟩ :=
    exists_weakGradient_limit_of_sequence U q D hD hbound hq
  exact ⟨D₀, hgrad, hb⟩

/-- Every point in a strong L2 closure inherits the same genuine weak
gradient bound. This form applies directly to compact node closures. -/
theorem exists_weakGradient_of_mem_closure
    {S : Set (Lp (MatrixFiber rank) 2 (domainMeasure U))} {M : ℝ}
    (hS : ∀ q ∈ S, ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U q D ∧ ‖D‖ ≤ M)
    {q : Lp (MatrixFiber rank) 2 (domainMeasure U)} (hq : q ∈ closure S) :
    ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      WeakGradient U q D ∧ ‖D‖ ≤ M :=
  closure_minimal hS (isClosed_exists_weakGradient_norm_le U M) hq

end
end YangMillsUniqueness.Spatial.WeakGradientLimit
