import YangMillsUniqueness.Geometry.MetricPatchWeakPairing
import YangMillsUniqueness.Spatial.BoundedTestValueLimit

/-! The actual metric-volume curvature pairing against bounded W1,2
test data at a bare L2 connection. Its coordinate formula, integrability,
continuity, bound and approximation limit are proved for the same fields. -/

namespace YangMillsUniqueness.Geometry.MetricPatchCovariantPairing
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

abbrev OneSpace := MetricPatchWeakPairing.OneSpace (V := MatrixFiber rank) s
abbrev TwoSpace := MetricPatchWeakPairing.TwoSpace (V := MatrixFiber rank) s
abbrev BoundedSpace := Lp (CoefficientFiber rank) ∞ (domainMeasure s.U)

def curvaturePair (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) : ℝ :=
  twoPair s F (BoundedTestCovariantTensor.full (domainMeasure s.U) D a ψ)

def integrand (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) (y : Domain) : ℝ :=
  RiemannianChartVolume.density p y*((1/2 : ℝ)*(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    ((metric p y)⁻¹ i j*(metric p y)⁻¹ k l)*inner ℝ (F y i k)
      (D y l j-D y j l+⁅a y j,ψ y l⁆-⁅a y l,ψ y j⁆)))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
private theorem integrand_ae (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) :
    twoIntegrand s F (BoundedTestCovariantTensor.full (domainMeasure s.U) D a ψ) =ᵐ[domainMeasure s.U]
      integrand s F D a ψ := by
  filter_upwards [BoundedTestCovariantTensor.full_ae (domainMeasure s.U) D a ψ] with y hy
  dsimp only [twoIntegrand,integrand]
  simp_rw [hy]

theorem integrable (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) : Integrable (integrand s F D a ψ) (domainMeasure s.U) :=
  (two_integrable s F (BoundedTestCovariantTensor.full (domainMeasure s.U) D a ψ)).congr (integrand_ae s F D a ψ)

theorem eq_integral (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) :
    curvaturePair s F D a ψ = ∫ y, integrand s F D a ψ y ∂domainMeasure s.U :=
  (two_eq_integral s F (BoundedTestCovariantTensor.full (domainMeasure s.U) D a ψ)).trans
    (integral_congr_ae (integrand_ae s F D a ψ))

theorem norm_le (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) :
    ‖curvaturePair s F D a ψ‖ ≤ twoBound (V := MatrixFiber rank) s*‖F‖*(2*‖D‖+4*‖ψ‖*‖a‖) :=
  (two_norm_le s F (BoundedTestCovariantTensor.full (domainMeasure s.U) D a ψ)).trans
    (mul_le_mul_of_nonneg_left (BoundedTestCovariantTensor.norm_full_le (domainMeasure s.U) D a ψ)
      (mul_nonneg (twoBound_nonneg (V := MatrixFiber rank) s) (norm_nonneg F)))

theorem continuous_pair (ψ : BoundedSpace (rank := rank) s) :
    Continuous (fun z : TwoSpace (rank := rank) s × TwoSpace (rank := rank) s × OneSpace (rank := rank) s =>
      curvaturePair s z.1 z.2.1 z.2.2 ψ) := by
  have hc : Continuous (fun z : TwoSpace (rank := rank) s × TwoSpace (rank := rank) s × OneSpace (rank := rank) s =>
      BoundedTestCovariantTensor.full (domainMeasure s.U) z.2.1 z.2.2 ψ) :=
    ((BoundedTestCovariantTensor.exteriorLp (domainMeasure s.U)).continuous.comp
      (continuous_fst.comp continuous_snd)).add
      ((BoundedTestCovariantTensor.perturbation (domainMeasure s.U) ψ).continuous.comp
        (continuous_snd.comp continuous_snd))
  change Continuous (fun z : TwoSpace (rank := rank) s × TwoSpace (rank := rank) s × OneSpace (rank := rank) s =>
    (1/2 : ℝ)*inner ℝ z.1 (twoOperator (V := MatrixFiber rank) s (BoundedTestCovariantTensor.full (domainMeasure s.U) z.2.1 z.2.2 ψ)))
  exact continuous_const.mul (continuous_fst.inner ((twoOperator (V := MatrixFiber rank) s).continuous.comp hc))

theorem tendsto_onePair (b : OneSpace (rank := rank) s)
    (Q : ℕ → OneSpace (rank := rank) s) (Q₀ : OneSpace (rank := rank) s)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) :
    Tendsto (fun n => onePair s b (Q n)) atTop (𝓝 (onePair s b Q₀)) :=
  tendsto_const_nhds.inner (((oneOperator (V := MatrixFiber rank) s).continuous.tendsto Q₀).comp hQ)

theorem tendsto_curvaturePair (F : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (Q : ℕ → OneSpace (rank := rank) s) (Q₀ : OneSpace (rank := rank) s)
    (D : ℕ → TwoSpace (rank := rank) s) (D₀ : TwoSpace (rank := rank) s)
    (ψ : ℕ → BoundedSpace (rank := rank) s) (ψ₀ : BoundedSpace (rank := rank) s)
    {C : ℝ} (hb : ∀ n, ∀ᵐ x ∂domainMeasure s.U, ‖ψ n x‖ ≤ C)
    (hb₀ : ∀ᵐ x ∂domainMeasure s.U, ‖ψ₀ x‖ ≤ C)
    (he : ∀ n, Q n =ᵐ[domainMeasure s.U] ψ n) (he₀ : Q₀ =ᵐ[domainMeasure s.U] ψ₀)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    Tendsto (fun n => curvaturePair s F (D n) a (ψ n)) atTop (𝓝 (curvaturePair s F D₀ a ψ₀)) := by
  have hf := BoundedTestCovariantLimit.tendsto_full (domainMeasure s.U) a D D₀ ψ ψ₀ hb hb₀
    (BoundedTestValueLimit.coordinate_inMeasure (domainMeasure s.U) Q Q₀ ψ ψ₀ hQ he he₀) hD
  change Tendsto (fun n => (1/2 : ℝ)*inner ℝ F (twoOperator (V := MatrixFiber rank) s (BoundedTestCovariantTensor.full (domainMeasure s.U) (D n) a (ψ n)))) atTop
    (𝓝 ((1/2 : ℝ)*inner ℝ F (twoOperator (V := MatrixFiber rank) s (BoundedTestCovariantTensor.full (domainMeasure s.U) D₀ a ψ₀))))
  exact (tendsto_const_nhds.inner (((twoOperator (V := MatrixFiber rank) s).continuous.tendsto _).comp hf)).const_mul (1/2 : ℝ)

end
end YangMillsUniqueness.Geometry.MetricPatchCovariantPairing
