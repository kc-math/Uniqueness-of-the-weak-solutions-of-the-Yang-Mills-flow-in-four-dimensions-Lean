import YangMillsUniqueness.Geometry.MetricPatchCovariantPairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded

/-! Passage through the actual separated time integral for bounded weak
tests in a compact metric patch. Uniform domination is derived from
strong test convergence, the common essential bound, and continuous L2
coefficient/curvature curves. No dominated-convergence premise is supplied. -/

namespace YangMillsUniqueness.Geometry.MetricWeakTestTimeLimit
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment MetricPatchWeakPairing MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem curve_bound {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max 0 B,le_max_left _ _,fun t ht => (hB t ht).trans (le_max_right _ _)⟩

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold ManifoldTangentMetric.I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace ManifoldTangentMetric.I x)]
  [IsContMDiffRiemannianBundle ManifoldTangentMetric.I (⊤ : ℕ∞) Domain
    (fun x : M => TangentSpace ManifoldTangentMetric.I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

def timeIntegrand (b a : ℝ → OneSpace (rank := rank) s) (F : ℝ → TwoSpace (rank := rank) s)
    (Q : OneSpace (rank := rank) s) (D : TwoSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  onePair s (b t) Q*deriv θ t-curvaturePair s (F t) D (a t) ψ*θ t

theorem continuousOn_timeIntegrand {b a : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (Q : OneSpace (rank := rank) s) (D : TwoSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) :
    ContinuousOn (timeIntegrand s b a F Q D ψ θ) (Icc 0 T) := by
  unfold timeIntegrand onePair curvaturePair twoPair
  have hc : ContinuousOn (fun t => BoundedTestCovariantTensor.full (domainMeasure s.U) D (a t) ψ) (Icc 0 T) := by
    change ContinuousOn (fun t => BoundedTestCovariantTensor.exteriorLp (domainMeasure s.U) D+
      BoundedTestCovariantTensor.perturbation (domainMeasure s.U) ψ (a t)) (Icc 0 T)
    exact (continuousOn_const (c := BoundedTestCovariantTensor.exteriorLp (domainMeasure s.U) D)).add
      ((BoundedTestCovariantTensor.perturbation (domainMeasure s.U) ψ).continuous.comp_continuousOn ha)
  exact ((hb.inner (continuousOn_const (c := oneOperator (V := MatrixFiber rank) s Q))).mul hθ.continuous_deriv_one.continuousOn).sub
    (((continuousOn_const (c := (1/2 : ℝ))).mul
      (hF.inner ((twoOperator (V := MatrixFiber rank) s).continuous.comp_continuousOn hc))).mul hθ.continuous.continuousOn)

theorem timeIntegrand_integrable {b a : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (Q : OneSpace (rank := rank) s) (D : TwoSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) :
    IntegrableOn (timeIntegrand s b a F Q D ψ θ) (Icc 0 T) :=
  (continuousOn_timeIntegrand s hb ha hF Q D ψ hθ).integrableOn_compact isCompact_Icc

theorem tendsto_integral {b a : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (Q : ℕ → OneSpace (rank := rank) s) (Q₀ : OneSpace (rank := rank) s)
    (D : ℕ → TwoSpace (rank := rank) s) (D₀ : TwoSpace (rank := rank) s)
    (ψ : ℕ → BoundedSpace (rank := rank) s) (ψ₀ : BoundedSpace (rank := rank) s)
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ n, ∀ᵐ x ∂domainMeasure s.U, ‖ψ n x‖ ≤ C)
    (hψ₀ : ∀ᵐ x ∂domainMeasure s.U, ‖ψ₀ x‖ ≤ C)
    (he : ∀ n, Q n =ᵐ[domainMeasure s.U] ψ n) (he₀ : Q₀ =ᵐ[domainMeasure s.U] ψ₀)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hD : Tendsto D atTop (𝓝 D₀))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) :
    Tendsto (fun n => ∫ t in Icc 0 T, timeIntegrand s b a F (Q n) (D n) (ψ n) θ t) atTop
      (𝓝 (∫ t in Icc 0 T, timeIntegrand s b a F Q₀ D₀ ψ₀ θ t)) := by
  obtain ⟨B,hB,hbB⟩ := curve_bound hb
  obtain ⟨A,hA,haA⟩ := curve_bound ha
  obtain ⟨H,hH,hFH⟩ := curve_bound hF
  obtain ⟨R,hR,hθR⟩ := curve_bound (T := T) hθ.continuous.continuousOn
  obtain ⟨S,hS,hθS⟩ := curve_bound (T := T) hθ.continuous_deriv_one.continuousOn
  obtain ⟨U,hU,hQU⟩ := (Metric.isBounded_range_of_tendsto Q hQ).exists_pos_norm_le
  obtain ⟨V,hV,hDV⟩ := (Metric.isBounded_range_of_tendsto D hD).exists_pos_norm_le
  let L := oneBound (V := MatrixFiber rank) s
  let K := twoBound (V := MatrixFiber rank) s
  have hL : 0 ≤ L := oneBound_nonneg (V := MatrixFiber rank) s
  have hK : 0 ≤ K := twoBound_nonneg (V := MatrixFiber rank) s
  have hψn (n : ℕ) : ‖ψ n‖ ≤ C := BoundedTestValueLimit.norm_top_le (domainMeasure s.U) (ψ n) hC (hψ n)
  let bound := L*B*U*S+K*H*(2*V+4*C*A)*R
  apply tendsto_integral_of_dominated_convergence (fun _ => bound)
    (fun n => (timeIntegrand_integrable s hb ha hF (Q n) (D n) (ψ n) hθ).aestronglyMeasurable)
    (integrable_const bound)
  · intro n
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    have hq : ‖Q n‖ ≤ U := hQU _ (mem_range_self n)
    have hd : ‖D n‖ ≤ V := hDV _ (mem_range_self n)
    have h₁ : ‖onePair s (b t) (Q n)‖ ≤ L*B*U :=
      (one_norm_le s (b t) (Q n)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hbB t ht) hL) hq (norm_nonneg _) (mul_nonneg hL hB))
    have hterm : 2*‖D n‖+4*‖ψ n‖*‖a t‖ ≤ 2*V+4*C*A :=
      add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hψn n) (by norm_num)) (haA t ht)
          (norm_nonneg _) (mul_nonneg (by norm_num) hC))
    have h₂ : ‖curvaturePair s (F t) (D n) (a t) (ψ n)‖ ≤ K*H*(2*V+4*C*A) :=
      (MetricPatchCovariantPairing.norm_le s (F t) (D n) (a t) (ψ n)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hFH t ht) hK) hterm (by positivity) (mul_nonneg hK hH))
    calc
      _ ≤ ‖onePair s (b t) (Q n)*deriv θ t‖+‖curvaturePair s (F t) (D n) (a t) (ψ n)*θ t‖ := norm_sub_le _ _
      _ = ‖onePair s (b t) (Q n)‖*‖deriv θ t‖+‖curvaturePair s (F t) (D n) (a t) (ψ n)‖*‖θ t‖ := by rw [norm_mul,norm_mul]
      _ ≤ bound := add_le_add
        (mul_le_mul h₁ (hθS t ht) (norm_nonneg _) (by positivity))
        (mul_le_mul h₂ (hθR t ht) (norm_nonneg _) (by positivity))
  · exact Eventually.of_forall fun t =>
      ((tendsto_onePair s (b t) Q Q₀ hQ).mul_const (deriv θ t)).sub
        ((tendsto_curvaturePair s (F t) (a t) Q Q₀ D D₀ ψ ψ₀ hψ hψ₀ he he₀ hQ hD).mul_const (θ t))

theorem equation_of_approximations {b a : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (Q : ℕ → OneSpace (rank := rank) s) (Q₀ : OneSpace (rank := rank) s)
    (D : ℕ → TwoSpace (rank := rank) s) (D₀ : TwoSpace (rank := rank) s)
    (ψ : ℕ → BoundedSpace (rank := rank) s) (ψ₀ : BoundedSpace (rank := rank) s)
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ n, ∀ᵐ x ∂domainMeasure s.U, ‖ψ n x‖ ≤ C)
    (hψ₀ : ∀ᵐ x ∂domainMeasure s.U, ‖ψ₀ x‖ ≤ C)
    (he : ∀ n, Q n =ᵐ[domainMeasure s.U] ψ n) (he₀ : Q₀ =ᵐ[domainMeasure s.U] ψ₀)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hD : Tendsto D atTop (𝓝 D₀))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hEq : ∀ n, (∫ t in Icc 0 T, timeIntegrand s b a F (Q n) (D n) (ψ n) θ t) = 0) :
    (∫ t in Icc 0 T, timeIntegrand s b a F Q₀ D₀ ψ₀ θ t) = 0 := by
  have ht := tendsto_integral s hb ha hF Q Q₀ D D₀ ψ ψ₀ hC hψ hψ₀ he he₀ hQ hD hθ
  have heq : (fun n => ∫ t in Icc 0 T, timeIntegrand s b a F (Q n) (D n) (ψ n) θ t) =
      fun _ : ℕ => (0 : ℝ) := funext hEq
  rw [heq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end
end YangMillsUniqueness.Geometry.MetricWeakTestTimeLimit
