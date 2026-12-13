import YangMillsUniqueness.Geometry.OriginalSmoothSourceCoordinates
import YangMillsUniqueness.Geometry.OriginalSmoothSourceConnection
import YangMillsUniqueness.Geometry.OriginalGaugeAffineCoordinates

/-! The SAME actual source L2 deviation plus the FULL original reference
is the given source's literal total potential on every genuine original
coordinate/frame patch. No gauge action or desired compatibility is input. -/
namespace YangMillsUniqueness.Geometry.OriginalSmoothSourceTotalCoordinates
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

variable {rank : ℕ} {M Z ι : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
variable {J : Set ℝ}
  (s : OriginalPrincipalSmoothSourceDifference.Data G (PrincipalBundleAtlas.cocycle G proj d) J)
  (hJ : IsOpen J)
local notation "source" => OriginalSmoothSourceConnection.source G c s hJ

/-- Every valid original patch retains the actual total principal
potential, including the full reference and central terms. -/
theorem total_potential_ae (i : ι) (p : M) (r : Patch p)
    (hframe : MapsTo (chartAt Domain p).symm r.K ((PrincipalBundleAtlas.cocycle G proj d).baseSet i))
    {t : ℝ} (ht : t∈J) :
    ∀ᵐ y∂domainMeasure r.U,∀ n : Fin 4,
      OriginalPrincipalReference.potential G c i p y n+
        OriginalGaugeAffineCoordinates.coefficient G proj d i p
          (CocycleSmoothDeviationCoordinates.ambient G c (source t)) y n=
      s.potential t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n) := by
  filter_upwards [OriginalSmoothSourceCoordinates.original_coefficients_ae G c (source t) i p r,
    ae_restrict_mem r.open_patch.measurableSet] with y hy hmem
  have hs : y∈SmoothBundleFrame.source (OriginalPrincipalReference.frame G c i)
      (OriginalPrincipalReference.frame G c i) p :=
    ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target (r.patch_target hmem),
      hframe (r.patch_compact hmem),hframe (r.patch_compact hmem)⟩,
      (chartAt Domain p).right_inv (r.patch_target hmem)⟩
  intro n
  have hcoef := hy n
  rw [OriginalSmoothSourceConnection.source_value G c s hJ ht] at hcoef
  have hf := OriginalPrincipalSmoothSourceDifference.field_coefficients G c s ht i p hs n
  change OriginalPrincipalReference.potential G c i p y n+
    BundleOneFormCoordinates.coefficients (OriginalPrincipalReference.frame G c i) p
      (CompactBundleL2Space.representative (CocycleSmoothDeviationCoordinates.ambient G c (source t))) y n=_
  rw [hcoef,hf]
  abel

end
end YangMillsUniqueness.Geometry.OriginalSmoothSourceTotalCoordinates
