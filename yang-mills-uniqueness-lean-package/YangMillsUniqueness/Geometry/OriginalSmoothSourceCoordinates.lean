import YangMillsUniqueness.Geometry.CocycleSmoothDeviationCoordinates
import YangMillsUniqueness.Geometry.OriginalPrincipalReference

/-! A given genuine global smooth source has the SAME literal ORIGINAL
one-form coefficients after its actual global L2 embedding. -/
namespace YangMillsUniqueness.Geometry.OriginalSmoothSourceCoordinates
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)

private theorem representative_on_patch (ψ : CocycleWeakFlowSetting.Test G c)
    (j : CocycleWeakFlowSetting.Index G c) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches j).region,
      CompactBundleL2Space.representative (CocycleSmoothDeviationCoordinates.ambient G c ψ) x=ψ.oneForm x := by
  apply (RiemannianPatchAE.ae_iff (patches j)).mpr
  filter_upwards [CompactBundleL2Space.representative_coefficients
      (CocycleSmoothDeviationCoordinates.ambient G c ψ) j,
    CocycleSmoothDeviationCoordinates.native_ae G c ψ j,
    ae_restrict_mem (patches j).open_patch.measurableSet] with y hc hn hy
  apply BundleOverlapCoefficients.coefficients_injective (frames j) (centers j) _ _
    ((patches j).patch_target hy) (CompactBundleCover.frame_domain j hy)
  intro n
  exact (hc n).trans (congrArg (fun C : CoefficientFiber rank=>C n) hn)

/-- Actual bundle-section AE identity, before any chart is chosen. -/
theorem ambient_representative_ae (ψ : CocycleWeakFlowSetting.Test G c) :
    ∀ᵐ x ∂RiemannianVolume.volume,
      CompactBundleL2Space.representative (CocycleSmoothDeviationCoordinates.ambient G c ψ) x=ψ.oneForm x := by
  have hcover : (⋃ j : CocycleWeakFlowSetting.Index G c,(patches j).region)=univ :=
    eq_univ_of_forall fun x=>mem_iUnion.mpr (CompactBundleCover.covers (rank := rank) (E := AmbientFiber) x)
  have h := (ae_restrict_iUnion_iff _ _).mpr (representative_on_patch G c ψ)
  rwa [hcover,Measure.restrict_univ] at h

/-- In every valid ORIGINAL frame and original patch, the embedded
source deviation has the literal original smooth coefficient AE. -/
theorem original_coefficients_ae (ψ : CocycleWeakFlowSetting.Test G c)
    (i : ι) (p : M) (s : IntrinsicMetricPatch.Patch p) :
    ∀ᵐ y ∂domainMeasure s.U,∀ n : Fin 4,
      BundleOneFormCoordinates.coefficients (OriginalPrincipalReference.frame G c i) p
        (CompactBundleL2Space.representative (CocycleSmoothDeviationCoordinates.ambient G c ψ)) y n=
      BundleOneFormCoordinates.coefficients (OriginalPrincipalReference.frame G c i) p ψ.oneForm y n := by
  filter_upwards [(RiemannianPatchAE.ae_iff s).mp
    (ae_restrict_of_ae (ambient_representative_ae G c ψ))] with y hy
  intro n
  exact congrArg (fun F : TangentSpace I ((chartAt Domain p).symm y)→L[ℝ]
    CocycleCanonicalFrames.Ambient G c ((chartAt Domain p).symm y)=>
      (OriginalPrincipalReference.frame G c i).continuousLinearMapAt ℝ ((chartAt Domain p).symm y)
        (F (frame p ((chartAt Domain p).symm y) n))) hy

end
end YangMillsUniqueness.Geometry.OriginalSmoothSourceCoordinates
