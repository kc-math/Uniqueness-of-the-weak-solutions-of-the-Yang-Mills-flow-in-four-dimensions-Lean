import YangMillsUniqueness.Geometry.GeometricFlowEquation
import YangMillsUniqueness.Geometry.CocycleCurvatureGraphLift
import YangMillsUniqueness.Model.StruweTemporalPrefix
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Faithful original weak curvature and PDE data transfer to constructed
all-time intrinsic fields by actual weak-graph uniqueness and integrals.
No desired equation for the new fields, Model or norm premise is input. -/
namespace YangMillsUniqueness.Geometry.OriginalWeakFlowTransfer
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem differential_test_integral_prefix {T σ : ℝ} (hσ : σ≤T)
    {η : ℝ→ℝ} (hη : Model.IsTimeTest σ η) (f g : ℝ→ℝ) :
    (∫ t in Icc 0 T,f t*deriv η t-g t*η t)=
      (∫ t in Icc 0 σ,f t*deriv η t-g t*η t) := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc_right hσ)
  intro t ht
  have hn : t∉tsupport η := fun h=>ht.2 ⟨(hη.2.2 h).1.le,(hη.2.2 h).2.le⟩
  have hd : deriv η t=0 := by
    by_contra hd
    exact hn (support_deriv_subset hd)
  rw [image_eq_zero_of_notMem_tsupport hn,hd,mul_zero,mul_zero,sub_self]

private theorem negative_integral_congr {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω→ℝ} (h : f=ᵐ[μ] g) :
    -(∫ x,f x∂μ)=-(∫ x,g x∂μ) := congrArg (fun z : ℝ=>-z) (integral_congr_ae h)

variable {rank : ℕ} {M ι : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

/-- Original good-time weak curvature and constructed weak curvature
are the SAME intrinsic field AE. No curvature/norm limit is assumed. -/
theorem curvature_ae_of_graphs {μ : Measure ℝ}
    {a b : ℝ→Coefficient G c} {F H : ℝ→Curvature G c}
    (hab : a=ᵐ[μ] b)
    (hF : ∀ᵐ t∂μ,CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (hH : ∀ᵐ t∂μ,CocycleCurvatureGraphLift.HasWeakCurvature G c (b t) (H t)) :
    F=ᵐ[μ] H := by
  filter_upwards [hab,hF,hH] with t hab hF hH
  rw [hab] at hF
  exact CocycleCurvatureGraphLift.unique_curvature G c hF hH

/-- Actual AE equality of physical coefficient and curvature fields
preserves the literal metric-volume distributional equation. -/
theorem distributional_congr {T : ℝ}
    {a b : ℝ→Coefficient G c} {F H : ℝ→Curvature G c}
    (hab : a=ᵐ[volume.restrict (Icc 0 T)] b)
    (hFH : F=ᵐ[volume.restrict (Icc 0 T)] H)
    (hPDE : DistributionalFlow G c a F T) : DistributionalFlow G c b H T := by
  intro ψ η hη
  calc
    (∫ t in Icc 0 T,testPair G c (b t) ψ*deriv η t-curvaturePair G c (b t) (H t) ψ*η t)=
        ∫ t in Icc 0 T,testPair G c (a t) ψ*deriv η t-curvaturePair G c (a t) (F t) ψ*η t := by
      apply integral_congr_ae
      filter_upwards [hab,hFH] with t ha hF
      rw [←ha,←hF]
    _=0 := hPDE ψ η hη

/-- The ORIGINAL PDE and original good-time curvature graph imply the
PDE for the constructed fields. Their compatibility is derived by weak
curvature uniqueness, not supplied as a new PDE contract. -/
theorem distributional_of_ae_graphs {T : ℝ}
    {a b : ℝ→Coefficient G c} {F H : ℝ→Curvature G c}
    (hab : a=ᵐ[volume.restrict (Icc 0 T)] b)
    (hF : ∀ᵐ t∂volume.restrict (Icc 0 T),CocycleCurvatureGraphLift.HasWeakCurvature G c (a t) (F t))
    (hH : ∀ᵐ t∂volume.restrict (Icc 0 T),CocycleCurvatureGraphLift.HasWeakCurvature G c (b t) (H t))
    (hPDE : DistributionalFlow G c a F T) : DistributionalFlow G c b H T :=
  distributional_congr G c hab (curvature_ae_of_graphs G c hab hF hH) hPDE

/-- Restriction of the honest original weak equation uses the actual
compact time-test support; no separate prefix PDE assumption is needed. -/
theorem distributional_restrict {T σ : ℝ} (hσ : σ≤T)
    {a : ℝ→Coefficient G c} {F : ℝ→Curvature G c}
    (hPDE : DistributionalFlow G c a F T) : DistributionalFlow G c a F σ := by
  intro ψ η hη
  rw [←differential_test_integral_prefix hσ hη]
  exact hPDE ψ η (Model.StruweTemporalSolution.time_test_prefix hσ hη)

omit [T2Space M] in
/-- The genuine original weak coefficient derivative is preserved by
actual AE equality of coefficient and velocity representatives. -/
theorem weak_time_congr {T : ℝ}
    {a b v w : ℝ→Coefficient G c}
    (hab : a=ᵐ[volume.restrict (Icc 0 T)] b)
    (hvw : v=ᵐ[volume.restrict (Icc 0 T)] w)
    (hw : HasGeometricTimeDerivative G c a v T) : HasGeometricTimeDerivative G c b w T := by
  intro ζ η hη
  calc
    (∫ t in Icc 0 T,coefficientPair G c (b t) ζ*deriv η t)=
        ∫ t in Icc 0 T,coefficientPair G c (a t) ζ*deriv η t := by
      apply integral_congr_ae
      exact hab.mono fun t ht=>congrArg (fun x : Coefficient G c=>coefficientPair G c x ζ*deriv η t) ht.symm
    _=-(∫ t in Icc 0 T,coefficientPair G c (v t) ζ*η t) := hw ζ η hη
    _=-(∫ t in Icc 0 T,coefficientPair G c (w t) ζ*η t) := by
      apply negative_integral_congr
      exact hvw.mono fun t ht=>congrArg (fun x : Coefficient G c=>coefficientPair G c x ζ*η t) ht

end
end YangMillsUniqueness.Geometry.OriginalWeakFlowTransfer
