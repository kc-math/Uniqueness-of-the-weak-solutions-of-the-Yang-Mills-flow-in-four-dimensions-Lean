import YangMillsUniqueness.Geometry.MetricWeakTestTimeLimit
import YangMillsUniqueness.Analysis.TemporalDistributionalEquation

/-! Convert the actual local metric distributional equation to its
velocity form using the literal weak time derivative. All integrability
is proved. The fundamental lemma gives the interior time equation for
each fixed admitted spatial test; no universal exceptional set is assumed. -/

namespace YangMillsUniqueness.Geometry.MetricLocalVelocityEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem curvature_pair_integrable {a : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (D : TwoSpace (rank := rank) s) (P : BoundedSpace (rank := rank) s) :
    IntegrableOn (fun t => curvaturePair s (F t) D (a t) P) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => BoundedTestCovariantTensor.full (domainMeasure s.U) D (a t) P) (Icc 0 T) :=
    (continuousOn_const (c := BoundedTestCovariantTensor.exteriorLp (domainMeasure s.U) D)).add
      ((BoundedTestCovariantTensor.perturbation (domainMeasure s.U) P).continuous.comp_continuousOn ha)
  have he : ContinuousOn (fun t => curvaturePair s (F t) D (a t) P) (Icc 0 T) :=
    (continuousOn_const (c := (1/2 : ℝ))).mul (hF.inner ((twoOperator (V := MatrixFiber rank) s).continuous.comp_continuousOn hc))
  exact he.integrableOn_compact isCompact_Icc

theorem distributional_iff_velocity {b a v : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) (hw : Model.HasWeakTimeDerivative b v T)
    (Q : OneSpace (rank := rank) s) (D : TwoSpace (rank := rank) s) (P : BoundedSpace (rank := rank) s)
    {θ : ℝ → ℝ} (hθ : Model.IsTimeTest T θ) :
    ((∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s b a F Q D P θ t)=0) ↔
      ((∫ t in Icc 0 T, (onePair s (v t) Q+curvaturePair s (F t) D (a t) P)*θ t)=0) :=
  TemporalDistributionalEquation.distributional_iff_variational hb hv hw
    (curvature_pair_integrable s ha hF D P) (oneOperator (V := MatrixFiber rank) s Q) hθ

theorem velocity_integrable {a v : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (Q : OneSpace (rank := rank) s) (D : TwoSpace (rank := rank) s) (P : BoundedSpace (rank := rank) s) :
    IntegrableOn (fun t => onePair s (v t) Q+curvaturePair s (F t) D (a t) P) (Icc 0 T) :=
  ((hv.integrable (by norm_num)).inner_const (oneOperator (V := MatrixFiber rank) s Q)).add (curvature_pair_integrable s ha hF D P)

theorem ae_velocity_equation {b a v : ℝ → OneSpace (rank := rank) s}
    {F : ℝ → TwoSpace (rank := rank) s} {T : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) (hw : Model.HasWeakTimeDerivative b v T)
    (Q : OneSpace (rank := rank) s) (D : TwoSpace (rank := rank) s) (P : BoundedSpace (rank := rank) s)
    (hEq : ∀ θ : ℝ → ℝ, Model.IsTimeTest T θ →
      (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand s b a F Q D P θ t)=0) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T →
      onePair s (v t) Q+curvaturePair s (F t) D (a t) P=0 := by
  have hi := velocity_integrable s ha hF hv Q D P
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hi.locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
  intro θ hθ hc hs
  have ht : Model.IsTimeTest T θ := ⟨hθ,hc,hs⟩
  have he := (distributional_iff_velocity s hb ha hF hv hw Q D P ht).mp (hEq θ ht)
  simpa only [smul_eq_mul,mul_comm] using he

end
end YangMillsUniqueness.Geometry.MetricLocalVelocityEquation
