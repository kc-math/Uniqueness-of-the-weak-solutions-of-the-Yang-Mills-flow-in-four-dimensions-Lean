import YangMillsUniqueness.Geometry.MetricPatchCovariantPairing
import YangMillsUniqueness.Spatial.CriticalTestCovariantTensor

/-! The actual metric-volume curvature pairing for critical L4 tests
and L4 connections with an L2 test derivative. Strong critical value and
L2 derivative limits preserve the pairing and the velocity expression. -/

namespace YangMillsUniqueness.Geometry.MetricCriticalTestPairing
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

def pair (F D : TwoSpace (V := MatrixFiber rank) s)
    (a ψ : Lp (CoefficientFiber rank) 4 (domainMeasure s.U)) : ℝ :=
  twoPair s F (CriticalTestCovariantTensor.full (domainMeasure s.U) D a ψ)

theorem norm_le (F D : TwoSpace (V := MatrixFiber rank) s)
    (a ψ : Lp (CoefficientFiber rank) 4 (domainMeasure s.U)) :
    ‖pair s F D a ψ‖≤twoBound (V := MatrixFiber rank) s*‖F‖*(2*‖D‖+4*‖a‖*‖ψ‖) :=
  (two_norm_le s F (CriticalTestCovariantTensor.full (domainMeasure s.U) D a ψ)).trans
    (mul_le_mul_of_nonneg_left (CriticalTestCovariantTensor.norm_full_le (domainMeasure s.U) D a ψ)
      (mul_nonneg (twoBound_nonneg (V := MatrixFiber rank) s) (norm_nonneg F)))

theorem tendsto_pair {J : Type*} {l : Filter J}
    {F D : J → TwoSpace (V := MatrixFiber rank) s} {F₀ D₀ : TwoSpace (V := MatrixFiber rank) s}
    {a ψ : J → Lp (CoefficientFiber rank) 4 (domainMeasure s.U)}
    {a₀ ψ₀ : Lp (CoefficientFiber rank) 4 (domainMeasure s.U)}
    (hF : Tendsto F l (𝓝 F₀)) (hD : Tendsto D l (𝓝 D₀))
    (ha : Tendsto a l (𝓝 a₀)) (hψ : Tendsto ψ l (𝓝 ψ₀)) :
    Tendsto (fun n => pair s (F n) (D n) (a n) (ψ n)) l (𝓝 (pair s F₀ D₀ a₀ ψ₀)) :=
  (hF.inner (((twoOperator s).continuous.tendsto _).comp
    (CriticalTestCovariantTensor.tendsto_full (domainMeasure s.U) hD ha hψ))).const_mul (1/2 : ℝ)

theorem eq_bounded (F D : TwoSpace (V := MatrixFiber rank) s)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure s.U)) (A : OneSpace (V := MatrixFiber rank) s)
    (ψ : Lp (CoefficientFiber rank) 4 (domainMeasure s.U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure s.U))
    (ha : a =ᵐ[domainMeasure s.U] A) (hψ : ψ =ᵐ[domainMeasure s.U] P) :
    pair s F D a ψ=MetricPatchCovariantPairing.curvaturePair s F D A P := by
  unfold pair MetricPatchCovariantPairing.curvaturePair
  rw [CriticalTestCovariantTensor.eq_bounded (domainMeasure s.U) D a A ψ P ha hψ]

theorem tendsto_expression {J : Type*} {l : Filter J}
    (v : OneSpace (V := MatrixFiber rank) s) (F : TwoSpace (V := MatrixFiber rank) s)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure s.U))
    {Q : J → OneSpace (V := MatrixFiber rank) s} {Q₀ : OneSpace (V := MatrixFiber rank) s}
    {D : J → TwoSpace (V := MatrixFiber rank) s} {D₀ : TwoSpace (V := MatrixFiber rank) s}
    {ψ : J → Lp (CoefficientFiber rank) 4 (domainMeasure s.U)}
    {ψ₀ : Lp (CoefficientFiber rank) 4 (domainMeasure s.U)}
    (hQ : Tendsto Q l (𝓝 Q₀)) (hD : Tendsto D l (𝓝 D₀)) (hψ : Tendsto ψ l (𝓝 ψ₀)) :
    Tendsto (fun n => onePair s v (Q n)+pair s F (D n) a (ψ n)) l
      (𝓝 (onePair s v Q₀+pair s F D₀ a ψ₀)) :=
  (tendsto_const_nhds.inner (((oneOperator s).continuous.tendsto _).comp hQ)).add
    (tendsto_pair s tendsto_const_nhds hD tendsto_const_nhds hψ)

end
end YangMillsUniqueness.Geometry.MetricCriticalTestPairing
