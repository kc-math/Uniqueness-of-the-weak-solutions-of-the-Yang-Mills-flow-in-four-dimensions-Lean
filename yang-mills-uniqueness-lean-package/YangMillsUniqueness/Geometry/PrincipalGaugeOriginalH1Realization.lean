import YangMillsUniqueness.Geometry.PrincipalAtlasH1Convergence
import YangMillsUniqueness.Geometry.PrincipalGaugeOriginalL2Realization

/-! The GIVEN original rough principal gauge is represented by ONE
canonical proper H1 gauge, from the PARTICULAR smooth approximation in
the literal original matrix H1 topology. No arbitrary group density,
canonical convergence or target H1 is a premise. -/
namespace YangMillsUniqueness.Geometry.PrincipalGaugeOriginalH1Realization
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
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "μ" => RiemannianVolume.volume (M := M)

variable [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  (a : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (F0 : PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (z0 : ∀ l : A,weakGraph (rank := rank) (a.patches l).U)
  (hz0 : ∀ l : A,MatrixH1Restriction.value (a.patches l).U (z0 l)
    =ᵐ[domainMeasure (a.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d F0
      (a.frameIndex l) ((chartAt Domain (a.centers l)).symm y))
  (F : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : ∀ n,PrincipalGaugeSmoothRealization.Smooth G proj d (F n))
  (z : ∀ l : A,ℕ→weakGraph (rank := rank) (a.patches l).U)
  (hz : ∀ l : A,∀ n,MatrixH1Restriction.value (a.patches l).U (z l n)
    =ᵐ[domainMeasure (a.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d (F n)
      (a.frameIndex l) ((chartAt Domain (a.centers l)).symm y))
  (hH1 : ∀ l : A,Tendsto (z l) atTop (𝓝 (z0 l)))

local notation "S" => fun n=>PrincipalGaugeSmoothRealization.realization G proj d (F n) (hF n)
local notation "B" => PrincipalGaugeSmoothRealization.associatedSection G proj d F0

include hz0 hz hH1 hF in
/-- Strong H1 convergence of the literal ORIGINAL matrix representatives
constructs a canonical H1 limit representing the GIVEN original gauge. -/
theorem exists_representing_limit : ∃ R : CocycleProperH1Gauge.Space G c,
    (∀ᵐ x ∂μ,CocycleProperH1Gauge.representative G c R x=B x) ∧
    Tendsto (fun n=>CocycleGaugeIntrinsicCompletion.pairEnergy G c (S n) R) atTop (𝓝 0) := by
  let Q0 : ∀ l : A,Lp (MatrixFiber rank) 2 (domainMeasure (a.patches l).U) :=
    fun l=>MatrixH1Restriction.value (a.patches l).U (z0 l)
  let Q : ℕ→∀ l : A,Lp (MatrixFiber rank) 2 (domainMeasure (a.patches l).U) :=
    fun n l=>MatrixH1Restriction.value (a.patches l).U (z l n)
  have hloc (l : A) : Tendsto (fun n=>Q n l) atTop (𝓝 (Q0 l)) :=
    ((MatrixH1Restriction.value (rank := rank) (a.patches l).U).continuous.tendsto (z0 l)).comp (hH1 l)
  have hC := PrincipalAtlasH1Convergence.intrinsic_cauchy G proj d a F hF z hz
    (fun l=>(hH1 l).cauchySeq)
  have hm := PrincipalGaugeOriginalL2Realization.target_aemeasurable G proj d a F0 Q0 hz0
  have hi := PrincipalGaugeOriginalL2Realization.target_integrable G proj d a F0 Q0 hz0
  have he := PrincipalGaugeOriginalL2Realization.relativeEnergy_tendsto G proj d a F0 Q0 hz0
    F hF Q (fun n l=>hz l n) hloc
  exact CocycleGaugeIntrinsicLimitIdentification.exists_representing_limit G c B hm hi S
    hC he

include hz0 hz hH1 hF in
/-- Target H1 membership is a conclusion, not a realization contract. -/
theorem target_hasLocalH1 : CocycleProperH1Gauge.HasLocalH1 G c B := by
  obtain ⟨R,hR,_⟩ := exists_representing_limit G proj d a F0 z0 hz0 F hF z hz hH1
  exact CocycleProperH1Gauge.hasLocalH1_congr G c hR R.property

end
end YangMillsUniqueness.Geometry.PrincipalGaugeOriginalH1Realization
