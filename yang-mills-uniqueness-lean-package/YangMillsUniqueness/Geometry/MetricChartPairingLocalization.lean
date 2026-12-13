import YangMillsUniqueness.Geometry.NormalizedMetricPointwisePairing
import YangMillsUniqueness.Geometry.MetricPatchWeakPairing
import YangMillsUniqueness.Spatial.SupportedChartIntegral

/-! The actual physical metric pairings localize to a chart image
when the actual test class vanishes off that image. Their full density
and one-form/two-form contractions are identified before transport. -/

namespace YangMillsUniqueness.Geometry.MetricChartPairingLocalization
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open MetricPatchWeakPairing NormalizedMetricPointwisePairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem one_integrand (A B : OneSpace (V := MatrixFiber rank) s) :
    oneIntegrand s A B =ᵐ[domainMeasure s.U] fun x => one (metric p x) (A x) (B x) := by
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
  rw [oneIntegrand,one_apply,RiemannianChartVolume.density_eq p (s.patch_target hx)]
  rfl

theorem two_integrand (F H : TwoSpace (V := MatrixFiber rank) s) :
    twoIntegrand s F H =ᵐ[domainMeasure s.U] fun x =>
      two (metric p x) (fun i k => F x i k) (fun i k => H x i k) := by
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
  rw [twoIntegrand,two_apply,RiemannianChartVolume.density_eq p (s.patch_target hx)]
  rfl

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem one_integrable (A B : OneSpace (V := MatrixFiber rank) s) :
    Integrable (fun x => one (metric p x) (A x) (B x)) (domainMeasure s.U) :=
  (MetricPatchWeakPairing.one_integrable s A B).congr (one_integrand s A B)

theorem two_integrable (F H : TwoSpace (V := MatrixFiber rank) s) :
    Integrable (fun x => two (metric p x) (fun i k => F x i k) (fun i k => H x i k)) (domainMeasure s.U) :=
  (MetricPatchWeakPairing.two_integrable s F H).congr (two_integrand s F H)

theorem one_eq_integral (A B : OneSpace (V := MatrixFiber rank) s) :
    onePair s A B=∫ x,one (metric p x) (A x) (B x) ∂domainMeasure s.U :=
  (MetricPatchWeakPairing.one_eq_integral s A B).trans (integral_congr_ae (one_integrand s A B))

theorem two_eq_integral (F H : TwoSpace (V := MatrixFiber rank) s) :
    twoPair s F H=∫ x,two (metric p x) (fun i k => F x i k) (fun i k => H x i k) ∂domainMeasure s.U :=
  (MetricPatchWeakPairing.two_eq_integral s F H).trans (integral_congr_ae (two_integrand s F H))

variable (w : NonlinearChartMeasure.Window) (hw : w.image⊆s.U)

include hw in
theorem one_to_image (A B : OneSpace (V := MatrixFiber rank) s)
    (hB : ∀ᵐ x ∂domainMeasure s.U,x∉w.image → B x=0) :
    onePair s A B=∫ x,one (metric p x) (A x) (B x) ∂w.targetMeasure := by
  rw [one_eq_integral s A B]
  apply SupportedChartIntegral.integral_image w hw
  filter_upwards [hB] with x hx
  intro hn
  rw [hx hn,one_zero_right]

include hw in
theorem two_to_image (F H : TwoSpace (V := MatrixFiber rank) s)
    (hH : ∀ᵐ x ∂domainMeasure s.U,x∉w.image → H x=0) :
    twoPair s F H=∫ x,two (metric p x) (fun i k => F x i k) (fun i k => H x i k) ∂w.targetMeasure := by
  rw [two_eq_integral s F H]
  apply SupportedChartIntegral.integral_image w hw
  filter_upwards [hH] with x hx
  intro hn
  simp only [hx hn,PiLp.zero_apply,two_zero_right]

end
end YangMillsUniqueness.Geometry.MetricChartPairingLocalization
