import YangMillsUniqueness.Geometry.GeometricPhysicalModelUniqueness
import YangMillsUniqueness.Geometry.GlobalSourceWeightedRealization

/-! Faithful GLOBAL source witnesses construct the actual local orbits
and Joint data. No cap, local orbit, source bound or comparison estimate
is a premise of this preterminal Model-flow uniqueness consumer. -/
namespace YangMillsUniqueness.Geometry.GlobalSourceModelUniqueness
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  (U : GlobalSourceWeightedRealization.Witness G c u)
  (V : GlobalSourceWeightedRealization.Witness G c v) (hT : 0<T)

include U V hT in
/-- Actual global witnesses supply every local orbit and Joint field
on a genuine strict prefix. The harmless fixed cap is chosen as one. -/
theorem connection_eq_on_prefix {σ t : ℝ} (hσ0 : 0<σ) (hσT : σ<T) (ht : t∈Ico 0 σ) :
    u.connection t=v.connection t := by
  have he := GeometricPhysicalModelUniqueness.connection_eq G c
    (u.restrictTime hT ⟨hσ0.le,hσT.le⟩) (v.restrictTime hT ⟨hσ0.le,hσT.le⟩) hσ0
    (fun _=>1) (by intro; norm_num)
    (GlobalSourceWeightedRealization.prefixOrbit G c u U hT hσ0 hσT)
    (GlobalSourceWeightedRealization.prefixOrbit G c v V hT hσ0 hσT)
    (GlobalSourceWeightedRealization.paired_joint G c u U hT hσ0 hσT v V) ht
  exact he

include U V hT in
/-- Preterminal physical connection equality with only the faithful
GLOBAL witnesses added to the already-realized SAME-initial Model flows. -/
theorem connection_eq {t : ℝ} (ht : t∈Ico 0 T) : u.connection t=v.connection t := by
  let σ := (t+T)/2
  have hσ0 : 0<σ := by dsimp only [σ];linarith [ht.1]
  have hσT : σ<T := by dsimp only [σ];linarith [ht.2]
  exact connection_eq_on_prefix G c u v U V hT hσ0 hσT
    ⟨ht.1,by dsimp only [σ];linarith [ht.2]⟩

end
end YangMillsUniqueness.Geometry.GlobalSourceModelUniqueness
