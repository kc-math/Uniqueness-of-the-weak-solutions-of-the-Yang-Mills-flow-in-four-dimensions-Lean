import YangMillsUniqueness.Geometry.OriginalGaugeReferenceAgreement
import YangMillsUniqueness.Geometry.OriginalGaugeAffineCoordinates
import YangMillsUniqueness.Geometry.PrincipalGaugeOriginalAEH1Realization

/-! A literal ORIGINAL weak TOTAL-potential action determines the SAME
constructed global inverse affine action. The global identity is a
conclusion, not an input. -/
namespace YangMillsUniqueness.Geometry.OriginalGaugeAffineAction
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

private theorem value_covariance {rank : ℕ} (K q p a a' C C' : MatrixFiber rank)
    (hK : MatrixFiber.transpose K*K=1) (hq : p=K*q*MatrixFiber.transpose K)
    (ha : a'=K*a*MatrixFiber.transpose K) (hC : C'=K*C*MatrixFiber.transpose K) :
    CocycleGaugeL2Multiplication.raw false p a'-CocycleGaugeL2Multiplication.raw true p C'=
      K*(CocycleGaugeL2Multiplication.raw false q a-CocycleGaugeL2Multiplication.raw true q C)*
        MatrixFiber.transpose K := by
  rw [hq,ha,hC,CocycleGaugeL2Multiplication.raw_covariance false K _ q a rfl hK,
    CocycleGaugeL2Multiplication.raw_covariance true K _ q C rfl hK,mul_sub,sub_mul]

private theorem ae_of_inter_cover {κ : Type*} [Fintype κ] (U : Set Domain) (W : κ→Set Domain)
    (hcover : ∀ x∈U,∃ q,x∈W q) (p : Domain→Prop)
    (hp : ∀ q,∀ᵐ x ∂domainMeasure (U∩W q),p x) : ∀ᵐ x ∂domainMeasure U,p x := by
  have he : (⋃ q,U∩W q)=U := by
    apply Subset.antisymm
    · exact iUnion_subset fun _=>inter_subset_left
    · intro x hx
      obtain ⟨q,hq⟩ := hcover x hx
      exact mem_iUnion.mpr ⟨q,hx,hq⟩
  have h := (ae_restrict_iUnion_iff (μ := (volume : Measure Domain)) (fun q=>U∩W q) p).mpr hp
  simpa only [domainMeasure,he] using h

variable {rank : ℕ} {M Z ι A : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "label" => CocycleCanonicalFrames.frameIndex G c
local notation "OneForm" => CocycleInverseAffineGaugeAction.OneForm G c
variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)
  (B : ∀ x : M,CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d) x)
  (hB : ∀ᵐ x ∂RiemannianVolume.volume,(show MatrixFiber rank from B x)∈G.carrier)
  (R : CocycleProperH1Gauge.Space G (PrincipalBundleAtlas.cocycle G proj d))
  (hR : ∀ᵐ x ∂RiemannianVolume.volume,
    CocycleProperH1Gauge.representative G (PrincipalBundleAtlas.cocycle G proj d) R x=B x)
  (z0 : ∀ l : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches l).U)
  (hz0 : ∀ l : A,MatrixH1Restriction.value (atlas.patches l).U (z0 l)
    =ᵐ[domainMeasure (atlas.patches l).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G (PrincipalBundleAtlas.cocycle G proj d)).localTriv
        (atlas.frameIndex l)).continuousLinearMapAt ℝ ((chartAt Domain (atlas.centers l)).symm y)
          (B ((chartAt Domain (atlas.centers l)).symm y)))
local notation "native" => CompactBundleL2Space.localValue (rank := rank) (E := AmbientFiber)
local notation "Q" => fun j=>CocycleProperH1Gauge.localGauge G c R j

private theorem action_native_ae (a : OneForm) (j : CocycleWeakFlowSetting.Index G c) :
    ∀ᵐ x ∂domainMeasure (patches j).U,∀ n : Fin 4,
      native j (CocycleInverseAffineGaugeAction.deviation G c R a) x n=
        CocycleGaugeL2Multiplication.raw false ((Q j).value.val x) (native j a x n)-
        CocycleGaugeL2Multiplication.raw true ((Q j).value.val x)
          (CocycleGaugeReferenceDerivative.native G c R j x n) := by
  have he := CocycleInverseAffineGaugeAction.deviation_localValue G c R a j
  filter_upwards [InverseAffineGaugeNative.value_ae (Q j)
    (CocycleGaugeReferenceDerivative.native G c R j) (native j a)] with x hx
  intro n
  exact (congrArg (fun z : Lp (CoefficientFiber rank) 2 (domainMeasure (patches j).U)=>z x n) he).trans (hx n)

include hB hR hz0 in
/-- The actual constructed affine action equals the GIVEN source native
class on each genuine original/canonical refinement intersection. -/
theorem native_on_window_ae (a b : OneForm)
    (he : OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas z0 a b)
    (j : CocycleWeakFlowSetting.Index G c) (q : PrincipalAtlasH1Convergence.WindowIndex G proj d atlas j) :
    ∀ᵐ x ∂domainMeasure ((patches j).U∩PrincipalAtlasH1Convergence.targetDomain G proj d atlas j q),
      ∀ n : Fin 4,native j (CocycleInverseAffineGaugeAction.deviation G c R a) x n=native j b x n := by
  filter_upwards [(action_native_ae G proj d R a j).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    OriginalGaugeReferenceAgreement.value_on_window_ae G proj d atlas B hB R hR z0 hz0 j q,
    OriginalGaugeReferenceAgreement.native_on_window_ae G proj d atlas B hB R hR z0 hz0 j q,
    OriginalGaugeAffineCoordinates.native_coordinates_on_window_ae G proj d atlas j a q,
    OriginalGaugeAffineCoordinates.native_coordinates_on_window_ae G proj d atlas j b q,
    (OriginalGaugeAffineCoordinates.transported_reference_ae G proj d atlas z0 B hB hz0 j a b he q).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))] with x hd hq hC ha hb hs
  intro n
  have hK : MatrixFiber.transpose (OriginalGaugeReferenceAgreement.transition G proj d atlas j q x)*
      OriginalGaugeReferenceAgreement.transition G proj d atlas j q x=1 := G.left_inverse (G.mat_mem _)
  exact (hd n).trans ((value_covariance _ _ _ _ _ _ _ hK hq (ha n) (hC n)).trans
    ((congrArg (fun X : MatrixFiber rank=>OriginalGaugeReferenceAgreement.transition G proj d atlas j q x*X*
      MatrixFiber.transpose (OriginalGaugeReferenceAgreement.transition G proj d atlas j q x)) (hs n).symm).trans
        (hb n).symm))

include hB hR hz0 in
/-- The actual finite compact refinement glues the derived native
identities; no atlas compatibility or cover premise is supplied. -/
theorem native_eq (a b : OneForm)
    (he : OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas z0 a b)
    (j : CocycleWeakFlowSetting.Index G c) :
    native j (CocycleInverseAffineGaugeAction.deviation G c R a)=native j b := by
  apply Lp.ext
  have hc (x : Domain) (hx : x∈(patches j).U) := PrincipalAtlasFiniteRefinement.covers G c atlas j
    ((patches j).patch_compact hx)
  filter_upwards [ae_of_inter_cover (patches j).U
      (PrincipalAtlasH1Convergence.targetDomain G proj d atlas j) hc
      (fun x=>∀ n : Fin 4,native j (CocycleInverseAffineGaugeAction.deviation G c R a) x n=native j b x n)
      (fun q=>native_on_window_ae G proj d atlas B hB R hR z0 hz0 a b he j q)] with x hx
  exact PiLp.ext hx

include hB hR hz0 in
/-- The literal ORIGINAL total connection equation entails equality to
the SAME already constructed global inverse affine action. -/
theorem deviation_eq (a b : OneForm)
    (he : OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas z0 a b) :
    CocycleInverseAffineGaugeAction.deviation G c R a=b := by
  apply Subtype.ext
  apply PiLp.ext
  intro j
  exact native_eq G proj d atlas B hB R hR z0 hz0 a b he j

variable {T : Type*} [Fintype A]
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  (F : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : ∀ n,PrincipalGaugeSmoothRealization.Smooth G proj d (F n))
  (z : ∀ l : A,ℕ→WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches l).U)
  (hz : ∀ l : A,∀ n,MatrixH1Restriction.value (atlas.patches l).U (z l n)
    =ᵐ[domainMeasure (atlas.patches l).U] fun y=>PrincipalGaugeSmoothRealization.coefficient G proj d (F n)
      (atlas.frameIndex l) ((chartAt Domain (atlas.centers l)).symm y))
  (hH1 : ∀ l : A,Tendsto (z l) atTop (𝓝 (z0 l)))

include hB hz0 hz hH1 hF in
/-- The PARTICULAR original smooth H1 approximation constructs ONE
canonical proper H1 gauge which realizes every supplied original total
action. Neither canonical target H1 nor a global action is an input. -/
theorem exists_representing_actions (a b : T→OneForm)
    (he : ∀ t,OriginalGaugeAffineCoordinates.TotalEquation G proj d atlas z0 (a t) (b t)) :
    ∃ R : CocycleProperH1Gauge.Space G c,
      (∀ᵐ x ∂RiemannianVolume.volume,CocycleProperH1Gauge.representative G c R x=B x) ∧
      Tendsto (fun n=>CocycleGaugeIntrinsicCompletion.pairEnergy G c
        (PrincipalGaugeSmoothRealization.realization G proj d (F n) (hF n)) R) atTop (𝓝 0) ∧
      ∀ t,CocycleInverseAffineGaugeAction.deviation G c R (a t)=b t := by
  obtain ⟨R,hR,hE⟩ := PrincipalGaugeOriginalAEH1Realization.exists_representing_limit G proj d atlas
    B hB z0 hz0 F hF z hz hH1
  exact ⟨R,hR,hE,fun t=>deviation_eq G proj d atlas B hB R hR z0 hz0 (a t) (b t) (he t)⟩

end
end YangMillsUniqueness.Geometry.OriginalGaugeAffineAction
