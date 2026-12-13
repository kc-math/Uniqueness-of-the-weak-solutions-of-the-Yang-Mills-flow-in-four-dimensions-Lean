import YangMillsUniqueness.Geometry.NormalizedMetricFluxScalarTesting
import YangMillsUniqueness.Spatial.LieScalarTestUniqueness

/-! Compact proper-Lie scalar tests identify the actual normalized
weighted forcing with the actual covariant metric flux divergence.
The fundamental lemma is applied to the genuine L2 difference field. -/

namespace YangMillsUniqueness.Geometry.NormalizedMetricFluxForcingIdentification
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open SmoothChartTwoFormH1 NormalizedMetricFluxDivergence
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
  (G : ClosedMatrixGroup rank)
local notation "w" => NormalizedChartTransitionWindow.window d

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem test_integrable (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (l : Fin 4) (v : MatrixFiber rank) :
    Integrable (fun y => φ y*inner ℝ (Q y l) v) (w).sourceMeasure := by
  letI : IsFiniteMeasure (domainMeasure (w).U) := (w).toWindow.source_finite
  have hi : Integrable (fun y => Q y l) (w).sourceMeasure :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) l).comp_memLp' (Lp.memLp Q)).integrable (by norm_num)
  have hp : MemLp φ (⊤ : ℝ≥0∞) (w).sourceMeasure := hφ.continuous.memLp_top_of_hasCompactSupport hc _
  have hφQ : Integrable (fun y => φ y • Q y l) (w).sourceMeasure := hi.smul_of_top_right (φ := φ) hp
  change Integrable (fun y => φ y*inner ℝ (Q y l) v) (domainMeasure (w).U)
  simpa only [real_inner_smul_left] using CovariantCompactScalarTesting.inner_integrable _ hφQ v

theorem weighted_forcing_eq_divergence
    (a Q : Lp (CoefficientFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure)
    (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D C : Gradients rank (NormalizedChartTransitionWindow.window d).U)
    (hw : ∀ i k,WeakGradient (NormalizedChartTransitionWindow.window d).U (F i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure]
      fun y => D i k y+WeakNeumannSolver.coefficientBracket (a y) (F i k y))
    (ha : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ j,a y j∈G.lie)
    (hQ : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ j,Q y j∈G.lie)
    (hF : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ i k,F i k y= -F k i y)
    (hFL : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ i k,F i k y∈G.lie)
    (hCL : ∀ᵐ y ∂(NormalizedChartTransitionWindow.window d).sourceMeasure,∀ i k j,C i k y j∈G.lie)
    (hEq : ∀ (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ⊆(NormalizedChartTransitionWindow.window d).U → ∀ l,∀ v∈G.lie,
      (∫ y,φ y*inner ℝ (Q y l) v ∂(NormalizedChartTransitionWindow.window d).sourceMeasure)+
      NormalizedMetricFluxScalarTesting.pair d F (CompactSingleLieOneForm.derivative φ l v hφ hc (NormalizedChartTransitionWindow.window d).sourceMeasure)
        a (CompactSingleLieOneForm.value φ l v hφ hc (NormalizedChartTransitionWindow.window d).sourceMeasure (⊤ : ℝ≥0∞))=0) :
    Q=divergence d F C := by
  letI : IsFiniteMeasure (domainMeasure (w).U) := (w).toWindow.source_finite
  let R := Q-divergence d F C
  have hR : ∀ᵐ y ∂(w).sourceMeasure,∀ j,R y j∈G.lie := by
    filter_upwards [Lp.coeFn_sub Q (divergence d F C),hQ,divergence_mem d G.lie F C hFL hCL] with y he hq hd
    intro j
    change (Q-divergence d F C) y j∈G.lie
    rw [he]
    exact G.lie.sub_mem (hq j) (hd j)
  have hz : R=0 := LieScalarTestUniqueness.coefficient_zero_of_tests (w).open_patch G.lie R hR (by
    intro φ hφ hc hu l v hv
    have ht := NormalizedMetricFluxScalarTesting.pair_tested d a F D C hw hC
      (ha.mono (fun _ hy j => G.lie_skew (hy j))) hF φ hφ hc hu l v
    have heq := hEq φ hφ hc hu l v hv
    rw [ht.2.2] at heq
    have he : (∫ y,φ y*inner ℝ (Q y l) v ∂(w).sourceMeasure)=
        ∫ y,φ y*inner ℝ (component d F C l y) v ∂(w).sourceMeasure := by linarith
    calc
      _ = ∫ y,(φ y*inner ℝ (Q y l) v-φ y*inner ℝ (component d F C l y) v) ∂(w).sourceMeasure := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub Q (divergence d F C),divergence_component_ae d F C] with y hs hd
        change R y=_ at hs
        rw [hs]
        change φ y*inner ℝ (Q y l-divergence d F C y l) v=_
        rw [hd l,inner_sub_left,mul_sub]
      _ = (∫ y,φ y*inner ℝ (Q y l) v ∂(w).sourceMeasure)-
          (∫ y,φ y*inner ℝ (component d F C l y) v ∂(w).sourceMeasure) := integral_sub (test_integrable d Q φ hφ hc l v) ht.2.1
      _ = 0 := sub_eq_zero.mpr he)
  exact sub_eq_zero.mp hz

end
end YangMillsUniqueness.Geometry.NormalizedMetricFluxForcingIdentification
