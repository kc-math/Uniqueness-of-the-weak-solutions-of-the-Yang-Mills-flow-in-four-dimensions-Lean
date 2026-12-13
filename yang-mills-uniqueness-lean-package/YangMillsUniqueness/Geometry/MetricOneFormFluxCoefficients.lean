import YangMillsUniqueness.Geometry.MetricOneFormScalarTesting
import YangMillsUniqueness.Geometry.MetricDensityPullback

/-! The actual Riemannian one-form pairing operator is the literal
density-cometric flux action. Symmetry follows from the genuine
positive-definite metric; the output/input indices are explicit. -/

namespace YangMillsUniqueness.Geometry.MetricOneFormFluxCoefficients
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology Matrix BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} (p : M)

theorem inverse_symmetric {x : Domain} (hx : x∈(chartAt Domain p).target) (i j : Fin 4) :
    (metric p x)⁻¹ i j=(metric p x)⁻¹ j i := by
  simpa only [star_trivial] using ((metric_posDef p hx).isHermitian.inv.apply j i)

theorem oneField_act {x : Domain} (hx : x∈(chartAt Domain p).target) (A : CoefficientFiber rank) :
    ChartMetricPairingOperator.oneField p x A=
      MetricDensityPullback.act (MetricDensityPullback.flux (metric p x)) A := by
  apply PiLp.ext
  intro i
  rw [MetricOneFormScalarTesting.oneField_apply,MetricDensityPullback.act_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [MetricDensityPullback.flux_apply,inverse_symmetric p hx i j]
  rfl

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (s : IntrinsicMetricPatch.Patch p)

theorem oneOperator_ae (A : MetricPatchWeakPairing.OneSpace (V := MatrixFiber rank) s) :
    MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s A =ᵐ[domainMeasure s.U] fun x =>
      MetricDensityPullback.act (MetricDensityPullback.flux (metric p x)) (A x) := by
  filter_upwards [MetricPatchWeakPairing.oneOperator_ae s A,ae_restrict_mem s.open_patch.measurableSet] with x he hx
  rw [he,oneField_act p (s.patch_target hx)]

end
end YangMillsUniqueness.Geometry.MetricOneFormFluxCoefficients
