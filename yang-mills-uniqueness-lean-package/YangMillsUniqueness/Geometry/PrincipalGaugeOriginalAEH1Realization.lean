import YangMillsUniqueness.Geometry.PrincipalGaugeOriginalH1Realization
import YangMillsUniqueness.Geometry.PrincipalGaugeAERepresentative

/-! Direct realization of the GIVEN original AE gauge from its literal
ORIGINAL matrix H1 data and PARTICULAR smooth approximation. Canonical
H1 membership and intrinsic convergence are conclusions. -/
namespace YangMillsUniqueness.Geometry.PrincipalGaugeOriginalAEH1Realization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric WeakSobolevClosed
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ} {M Z ι A : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z] [Fintype A]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "μ" => RiemannianVolume.volume (M := M)

variable [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  (a : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB : ∀ᵐ x ∂RiemannianVolume.volume,(show MatrixFiber rank from B x)∈G.carrier)
  (z0 : ∀ l : A,weakGraph (rank := rank) (a.patches l).U)
  (hz0 : ∀ l : A,MatrixH1Restriction.value (a.patches l).U (z0 l)
    =ᵐ[domainMeasure (a.patches l).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (a.frameIndex l)).continuousLinearMapAt ℝ ((chartAt Domain (a.centers l)).symm y)
          (B ((chartAt Domain (a.centers l)).symm y)))
  (F : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : ∀ n,PrincipalGaugeSmoothRealization.Smooth G proj d (F n))
  (z : ∀ l : A,ℕ→weakGraph (rank := rank) (a.patches l).U)
  (hz : ∀ l : A,∀ n,MatrixH1Restriction.value (a.patches l).U (z l n)
    =ᵐ[domainMeasure (a.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d (F n)
      (a.frameIndex l) ((chartAt Domain (a.centers l)).symm y))
  (hH1 : ∀ l : A,Tendsto (z l) atTop (𝓝 (z0 l)))
local notation "S" => fun n=>PrincipalGaugeSmoothRealization.realization G proj d (F n) (hF n)

include hB hz0 hz hH1 hF in
/-- The actual original AE target is represented by ONE canonical proper
H1 limit, using the SAME original matrix-H1 approximation. -/
theorem exists_representing_limit : ∃ R : CocycleProperH1Gauge.Space G c,
    (∀ᵐ x ∂μ,CocycleProperH1Gauge.representative G c R x=B x) ∧
    Tendsto (fun n=>CocycleGaugeIntrinsicCompletion.pairEnergy G c (S n) R) atTop (𝓝 0) := by
  let F0 := PrincipalGaugeAERepresentative.sectionOriginal G proj d B
  have htarget (l : A) : MatrixH1Restriction.value (a.patches l).U (z0 l)
      =ᵐ[domainMeasure (a.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d F0
        (a.frameIndex l) ((chartAt Domain (a.centers l)).symm y) :=
    (hz0 l).trans (Filter.EventuallyEq.symm (PrincipalGaugeAERepresentative.sectionOriginal_coefficient_ae G proj d B hB
      (a.frameIndex l) (a.centers l) (a.patches l) (a.closed_frame l)))
  obtain ⟨R,hR,hE⟩ := PrincipalGaugeOriginalH1Realization.exists_representing_limit G proj d a F0 z0
    htarget F hF z hz hH1
  exact ⟨R,Filter.EventuallyEq.trans hR (PrincipalGaugeAERepresentative.sectionOriginal_ae G proj d μ B hB),hE⟩

include hB hz0 hz hH1 hF in
/-- Actual canonical H1 membership is derived for the GIVEN AE target. -/
theorem target_hasLocalH1 : CocycleProperH1Gauge.HasLocalH1 G c B := by
  obtain ⟨R,hR,_⟩ := exists_representing_limit G proj d a B hB z0 hz0 F hF z hz hH1
  exact CocycleProperH1Gauge.hasLocalH1_congr G c hR R.property

end
end YangMillsUniqueness.Geometry.PrincipalGaugeOriginalAEH1Realization
