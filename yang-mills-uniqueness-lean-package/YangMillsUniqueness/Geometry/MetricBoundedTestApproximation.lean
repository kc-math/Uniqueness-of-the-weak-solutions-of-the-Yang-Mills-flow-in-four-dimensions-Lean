import YangMillsUniqueness.Geometry.MetricWeakTestTimeLimit
import YangMillsUniqueness.Spatial.LocalBoundedCovariantApproximation

/-! Constructed smooth bounded Lie tests in an actual compact metric
patch converge in the genuine weighted separated time integral for every
continuous L2 coefficient/connection/curvature curve. The same sequence
works for every curve; no approximation or time-limit premise is supplied. -/

namespace YangMillsUniqueness.Geometry.MetricBoundedTestApproximation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchCovariantPairing MetricWeakTestTimeLimit
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem exists_approximation (G : ClosedMatrixGroup rank)
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure s.U))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (hw : ∀ j, WeakGradient s.U (q j) (D j)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ∀ᵐ x ∂domainMeasure s.U, ‖q j x‖ ≤ C)
    (hl : ∀ j, ∀ᵐ x ∂domainMeasure s.U, q j x ∈ G.lie)
    {K : Set Domain} (hK : IsCompact K) (hKU : K ⊆ s.U)
    (hs : ∀ j, ∀ᵐ x ∂domainMeasure s.U, x ∉ K → q j x = 0) :
    ∃ (f : ℕ → Domain → CoefficientFiber rank)
      (Q : ℕ → OneSpace (rank := rank) s) (Dn : ℕ → TwoSpace (rank := rank) s)
      (ψ : ℕ → BoundedSpace (rank := rank) s) (ψ₀ : BoundedSpace (rank := rank) s),
      (∀ n j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f n x j)) ∧
      (∀ n x, ‖f n x‖ ≤ 2*C) ∧ (∀ n x j, f n x j ∈ G.lie) ∧
      (∀ n, HasCompactSupport (f n)) ∧ (∀ n, tsupport (f n) ⊆ s.U) ∧
      (∀ n, Q n =ᵐ[domainMeasure s.U] f n) ∧ (∀ n, ψ n =ᵐ[domainMeasure s.U] f n) ∧
      (ψ₀ =ᵐ[domainMeasure s.U] HilbertArrayLp.assemble (domainMeasure s.U) 2 q) ∧
      (∀ n, Dn n =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (fun i : Fin 4 =>
        WithLp.toLp 2 (fun j : Fin 4 => fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)))) ∧
      Tendsto Q atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure s.U) 2 q)) ∧
      Tendsto Dn atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure s.U) 2 D)) ∧
      (∀ n, ∀ᵐ x ∂domainMeasure s.U, ‖ψ n x‖ ≤ 2*C) ∧
      (∀ᵐ x ∂domainMeasure s.U, ‖ψ₀ x‖ ≤ 2*C) ∧
      (∀ (b a : ℝ → OneSpace (rank := rank) s) (F : ℝ → TwoSpace (rank := rank) s) (T : ℝ),
        ContinuousOn b (Icc 0 T) → ContinuousOn a (Icc 0 T) → ContinuousOn F (Icc 0 T) →
        ∀ (θ : ℝ → ℝ), ContDiff ℝ 1 θ →
          Tendsto (fun n => ∫ t in Icc 0 T, timeIntegrand s b a F (Q n) (Dn n) (ψ n) θ t) atTop
            (𝓝 (∫ t in Icc 0 T, timeIntegrand s b a F
              (HilbertArrayLp.assemble (domainMeasure s.U) 2 q)
              (HilbertArrayLp.assemble (domainMeasure s.U) 2 D) ψ₀ θ t))) := by
  obtain ⟨f,Q,Dn,ψ,ψ₀,hf,hb',hl',hc,hu,hQ,hψ,hψ₀,hd,hQt,hDt,_,_⟩ :=
    LocalBoundedCovariantApproximation.exists_approximation G 0 q D hw hC hb hl hK s.open_patch hKU hs
  have hbn (n : ℕ) : ∀ᵐ x ∂domainMeasure s.U, ‖ψ n x‖ ≤ 2*C := by
    filter_upwards [hψ n] with x hx
    rw [hx]
    exact hb' n x
  have hb₀ : ∀ᵐ x ∂domainMeasure s.U, ‖ψ₀ x‖ ≤ 2*C := by
    filter_upwards [hψ₀,HilbertArrayLp.assemble_ae (domainMeasure s.U) 2 q,ae_all_iff.mpr hb] with x he ha hm
    rw [he,ha]
    exact BoundedCompactOneFormApproximation.norm_array_le hC _ hm
  refine ⟨f,Q,Dn,ψ,ψ₀,hf,hb',hl',hc,hu,hQ,hψ,hψ₀,hd,hQt,hDt,hbn,hb₀,?_⟩
  intro b a F T hbc hac hFc θ hθ
  exact MetricWeakTestTimeLimit.tendsto_integral s hbc hac hFc Q _ Dn _ ψ ψ₀ (by positivity) hbn hb₀
    (fun n => (hQ n).trans (hψ n).symm) hψ₀.symm hQt hDt hθ

end
end YangMillsUniqueness.Geometry.MetricBoundedTestApproximation
