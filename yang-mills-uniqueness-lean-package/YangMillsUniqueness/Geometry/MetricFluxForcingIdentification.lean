import YangMillsUniqueness.Geometry.MetricFluxScalarTesting
import YangMillsUniqueness.Geometry.MetricOneFormScalarTesting
import YangMillsUniqueness.Spatial.LieScalarTestUniqueness

/-! The actual weak metric flow equation determines the same metric
flux divergence. Compact proper-Lie tests suffice; projection and the
fundamental lemma prove the L2 equality without irreducibility. -/

namespace YangMillsUniqueness.Geometry.MetricFluxForcingIdentification
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (G : ClosedMatrixGroup rank)
variable (F : TwoSpace (rank := rank) s) (a q : OneSpace (rank := rank) s)
  (f : MetricCurvatureFlux.Values (rank := rank) s) (D C : MetricCurvatureFlux.Derivatives (rank := rank) s)
  (hf : ∀ i k,f i k =ᵐ[(domainMeasure s.U)] fun x => F x i k)
  (hF : ∀ᵐ x ∂(domainMeasure s.U),∀ i k,F x i k = -F x k i)
  (hw : ∀ i k,WeakGradient s.U (f i k) (D i k))
  (hC : ∀ i k,C i k =ᵐ[(domainMeasure s.U)] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (f i k x))
  (ha : ∀ᵐ x ∂(domainMeasure s.U),∀ j,a x j∈G.lie) (hq : ∀ᵐ x ∂(domainMeasure s.U),∀ j,q x j∈G.lie)
  (hfLie : ∀ i k,∀ᵐ x ∂(domainMeasure s.U),f i k x∈G.lie) (hCLie : ∀ i k,∀ᵐ x ∂(domainMeasure s.U),∀ j,C i k x j∈G.lie)
  (hEq : ∀ (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ),
    tsupport φ⊆s.U → ∀ l,∀ v∈G.lie,
      MetricPatchWeakPairing.onePair s q (CompactSingleLieOneForm.value φ l v hφ hs (domainMeasure s.U) 2)+
      curvaturePair s F (CompactSingleLieOneForm.derivative φ l v hφ hs (domainMeasure s.U)) a
        (CompactSingleLieOneForm.value φ l v hφ hs (domainMeasure s.U) ∞)=0)

include hf hF hw hC ha hq hfLie hCLie hEq in
theorem weighted_forcing_eq_divergence :
    MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q=MetricCurvatureFlux.divergence s f C := by
  let R := MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q-MetricCurvatureFlux.divergence s f C
  have hR : ∀ᵐ x ∂(domainMeasure s.U),∀ j,R x j∈G.lie := by
    filter_upwards [Lp.coeFn_sub (MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q) (MetricCurvatureFlux.divergence s f C),
      MetricOneFormScalarTesting.oneOperator_mem_lie s G q hq,
      MetricCurvatureFlux.divergence_mem s G.lie f C hfLie hCLie] with x he hq hD
    intro j
    change (MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q-MetricCurvatureFlux.divergence s f C) x j∈G.lie
    rw [he]
    exact G.lie.sub_mem (hq j) (hD j)
  have hzero : R=0 := LieScalarTestUniqueness.coefficient_zero_of_tests s.open_patch G.lie R hR (by
    intro φ hφ hs hu l v hv
    have ht := MetricFluxScalarTesting.pair_tested s F a f D C hf hF hw hC
      (ha.mono (fun _ hx j => G.lie_skew (hx j))) φ hφ hs hu l v
    have heq := hEq φ hφ hs hu l v hv
    rw [MetricOneFormScalarTesting.pair_eq_scalar_integral,ht.2] at heq
    have he : (∫ x,φ x*inner ℝ (MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q x l) v ∂(domainMeasure s.U))=
        ∫ x,φ x*inner ℝ (MetricCurvatureFlux.divergenceComponent s f C l x) v ∂(domainMeasure s.U) := by linarith
    calc
      _ = ∫ x,(φ x*inner ℝ (MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q x l) v-
          φ x*inner ℝ (MetricCurvatureFlux.divergenceComponent s f C l x) v) ∂(domainMeasure s.U) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q) (MetricCurvatureFlux.divergence s f C),
          HilbertArrayLp.assemble_ae (domainMeasure s.U) 2 (MetricCurvatureFlux.divergenceComponent s f C)] with x hR hD
        change R x=_ at hR
        change MetricCurvatureFlux.divergence s f C x=_ at hD
        rw [hR]
        change φ x*inner ℝ (MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q x l-MetricCurvatureFlux.divergence s f C x l) v=_
        rw [hD,inner_sub_left,mul_sub]
      _ = (∫ x,φ x*inner ℝ (MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s q x l) v ∂(domainMeasure s.U))-
          (∫ x,φ x*inner ℝ (MetricCurvatureFlux.divergenceComponent s f C l x) v ∂(domainMeasure s.U)) :=
        integral_sub (MetricOneFormScalarTesting.test_integrable s q φ hφ hs l v) ht.1
      _ = 0 := sub_eq_zero.mpr he)
  exact sub_eq_zero.mp hzero

include hf hF hw hC ha hq hfLie hCLie hEq in
theorem forcing_norm_le :
    ‖q‖≤‖MetricCurvatureFlux.divergence s f C‖/(s.densityLower/s.traceBound) := by
  have hb := MetricOneFormScalarTesting.norm_le_div_weighted s q
  rwa [weighted_forcing_eq_divergence s G F a q f D C hf hF hw hC ha hq hfLie hCLie hEq] at hb

end
end YangMillsUniqueness.Geometry.MetricFluxForcingIdentification
