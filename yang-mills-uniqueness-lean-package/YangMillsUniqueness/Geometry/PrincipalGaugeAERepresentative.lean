import YangMillsUniqueness.Geometry.CocycleOriginalFrameMetric

/-! A canonical proper H1 AE gauge has a genuine pointwise ORIGINAL
principal automorphism representative. Identity is used only at exceptional
points. No measurability of a default frame selector is asserted. -/
namespace YangMillsUniqueness.Geometry.PrincipalGaugeAERepresentative
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
section AnySection
variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace Domain M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)

/-- This construction needs only AE properness, with NO H1 premise. -/
def sectionPoint
    (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
    (x : M) : G.Point :=
  if h : (show MatrixFiber rank from B x)∈G.carrier then ⟨B x,h⟩ else 1

def sectionOriginal
    (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x) :
    PrincipalGaugeOriginalClassification.Automorphism G proj d :=
  PrincipalGaugeAutomorphism.original G proj d (sectionPoint G proj d B)

theorem sectionPoint_ae (ν : Measure M)
    (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
    (hB : ∀ᵐ x ∂ν,(show MatrixFiber rank from B x)∈G.carrier) :
    (fun x=>G.mat (sectionPoint G proj d B x))=ᵐ[ν] B := by
  filter_upwards [hB] with x hx
  simp only [sectionPoint,dite_eq_left hx,ClosedMatrixGroup.mat]

theorem sectionOriginal_ae (ν : Measure M)
    (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
    (hB : ∀ᵐ x ∂ν,(show MatrixFiber rank from B x)∈G.carrier) :
    PrincipalGaugeSmoothRealization.associatedSection G proj d (sectionOriginal G proj d B)=ᵐ[ν] B := by
  filter_upwards [sectionPoint_ae G proj d ν B hB] with x he
  change G.mat (PrincipalGaugeOriginalClassification.multiplier G proj d
    (PrincipalGaugeAutomorphism.original G proj d (sectionPoint G proj d B)) x)=_
  rw [PrincipalGaugeOriginalClassification.multiplier_original]
  exact he
end AnySection

variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "μ" => RiemannianVolume.volume (M := M)

omit [CompactSpace M] in
/-- The repaired representative preserves every valid ORIGINAL local
matrix coefficient, even before target H1 has been constructed. -/
theorem sectionOriginal_coefficient_ae
    (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
    (hB : ∀ᵐ x ∂μ,(show MatrixFiber rank from B x)∈G.carrier)
    (i : ι) (p : M) (s : IntrinsicMetricPatch.Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.K ((c).baseSet i)) :
    ∀ᵐ y ∂domainMeasure s.U,
      PrincipalGaugeSmoothRealization.coefficient G proj d (sectionOriginal G proj d B) i ((chartAt Domain p).symm y)=
        ((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ
          ((chartAt Domain p).symm y) (B ((chartAt Domain p).symm y)) := by
  filter_upwards [(RiemannianPatchAE.ae_iff s).mp (ae_restrict_of_ae (sectionOriginal_ae G proj d μ B hB)),
    ae_restrict_mem s.open_patch.measurableSet] with y he hy
  exact (CocycleOriginalFrameMetric.associatedSection_original_coordinate G proj d
    (sectionOriginal G proj d B) i (hE (s.patch_compact hy))).symm.trans (congrArg
      (((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ
        ((chartAt Domain p).symm y)) he)

/-- A pointwise proper multiplier, without any Borel assertion about its
bare default-frame coordinates. -/
def point (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d)) : M→G.Point :=
  sectionPoint G proj d (CocycleProperH1Gauge.representative G c R)

theorem point_ae (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d)) :
    (fun x=>G.mat (point G proj d R x))=ᵐ[μ] CocycleProperH1Gauge.representative G c R :=
  sectionPoint_ae G proj d μ _ (CocycleProperH1Gauge.representative_proper G c R)

/-- A literal original fiber-preserving right-equivariant bijection. -/
def original (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d)) :
    PrincipalGaugeOriginalClassification.Automorphism G proj d :=
  PrincipalGaugeAutomorphism.original G proj d (point G proj d R)

theorem associatedSection_ae (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d)) :
    PrincipalGaugeSmoothRealization.associatedSection G proj d (original G proj d R)
      =ᵐ[μ] CocycleProperH1Gauge.representative G c R := by
  filter_upwards [point_ae G proj d R] with x he
  change G.mat (PrincipalGaugeOriginalClassification.multiplier G proj d
    (PrincipalGaugeAutomorphism.original G proj d (point G proj d R)) x)=_
  rw [PrincipalGaugeOriginalClassification.multiplier_original]
  exact he

theorem original_hasCanonicalH1 (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d)) :
    CocycleProperH1Gauge.HasLocalH1 G c
      (PrincipalGaugeSmoothRealization.associatedSection G proj d (original G proj d R)) :=
  CocycleProperH1Gauge.hasLocalH1_congr G c (associatedSection_ae G proj d R).symm R.property

/-- Every valid ORIGINAL-frame coefficient represents the SAME AE gauge. -/
theorem original_coefficient_ae
    (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d))
    (i : ι) (p : M) (s : IntrinsicMetricPatch.Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.K ((c).baseSet i)) :
    ∀ᵐ y ∂domainMeasure s.U,
      PrincipalGaugeSmoothRealization.coefficient G proj d (original G proj d R) i ((chartAt Domain p).symm y)=
        ((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ
          ((chartAt Domain p).symm y) (CocycleProperH1Gauge.representative G c R ((chartAt Domain p).symm y)) :=
  sectionOriginal_coefficient_ae G proj d (CocycleProperH1Gauge.representative G c R)
    (CocycleProperH1Gauge.representative_proper G c R) i p s hE

end
end YangMillsUniqueness.Geometry.PrincipalGaugeAERepresentative
