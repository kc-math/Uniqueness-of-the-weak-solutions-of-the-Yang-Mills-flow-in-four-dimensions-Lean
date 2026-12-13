import YangMillsUniqueness.Geometry.MetricPatchSubdomain
import YangMillsUniqueness.Geometry.MetricPatchWeakPairing

/-! Exact restriction of the actual metric-volume pairings when the
test factor vanishes off the subdomain. The inverse metric, density and
half-ordered two-form normalization are unchanged. -/

namespace YangMillsUniqueness.Geometry.MetricPairingRestriction
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing MetricPatchSubdomain
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ s.U)

theorem onePair_restrict (A Q : OneSpace (V := E) s)
    (hQ : ∀ᵐ x ∂domainMeasure s.U, x ∉ W → Q x=0) :
    onePair (patch s hW hWU) (mapLp s hW hWU 2 A) (mapLp s hW hWU 2 Q)=onePair s A Q := by
  have hp : oneIntegrand (patch s hW hWU) (mapLp s hW hWU 2 A) (mapLp s hW hWU 2 Q) =ᵐ[domainMeasure W]
      oneIntegrand s A Q := by
    filter_upwards [mapLp_ae s hW hWU 2 A,mapLp_ae s hW hWU 2 Q] with x ha hq
    dsimp only [oneIntegrand]
    rw [ha,hq]
  have hz : ∀ᵐ x ∂domainMeasure s.U, x ∉ W → oneIntegrand s A Q x=0 := by
    filter_upwards [hQ] with x hx
    intro hn
    dsimp only [oneIntegrand]
    rw [hx hn]
    simp
  rw [one_eq_integral,one_eq_integral]
  calc
    _ = ∫ x, oneIntegrand s A Q x ∂domainMeasure W := integral_congr_ae hp
    _ = _ := by
      change (∫ x, oneIntegrand s A Q x ∂volume.restrict W)=
        ∫ x, oneIntegrand s A Q x ∂volume.restrict s.U
      rw [← Measure.restrict_restrict_of_subset hWU]
      exact setIntegral_eq_integral_of_ae_compl_eq_zero hz

theorem twoPair_restrict (F H : TwoSpace (V := E) s)
    (hH : ∀ᵐ x ∂domainMeasure s.U, x ∉ W → H x=0) :
    twoPair (patch s hW hWU) (mapLp s hW hWU 2 F) (mapLp s hW hWU 2 H)=twoPair s F H := by
  have hp : twoIntegrand (patch s hW hWU) (mapLp s hW hWU 2 F) (mapLp s hW hWU 2 H) =ᵐ[domainMeasure W]
      twoIntegrand s F H := by
    filter_upwards [mapLp_ae s hW hWU 2 F,mapLp_ae s hW hWU 2 H] with x hf hh
    dsimp only [twoIntegrand]
    rw [hf,hh]
  have hz : ∀ᵐ x ∂domainMeasure s.U, x ∉ W → twoIntegrand s F H x=0 := by
    filter_upwards [hH] with x hx
    intro hn
    dsimp only [twoIntegrand]
    rw [hx hn]
    simp
  rw [two_eq_integral,two_eq_integral]
  calc
    _ = ∫ x, twoIntegrand s F H x ∂domainMeasure W := integral_congr_ae hp
    _ = _ := by
      change (∫ x, twoIntegrand s F H x ∂volume.restrict W)=
        ∫ x, twoIntegrand s F H x ∂volume.restrict s.U
      rw [← Measure.restrict_restrict_of_subset hWU]
      exact setIntegral_eq_integral_of_ae_compl_eq_zero hz

end
end YangMillsUniqueness.Geometry.MetricPairingRestriction
