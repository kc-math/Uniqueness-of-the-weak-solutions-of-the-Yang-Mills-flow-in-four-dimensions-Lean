import YangMillsUniqueness.Geometry.OriginalPrincipalReferenceOneForm
import YangMillsUniqueness.Geometry.SmoothOneFormLift
import YangMillsUniqueness.Geometry.GlobalSmoothSourceLocalization

/-! The FULL geometric local potentials of a given original smooth
principal connection give ONE global smooth Lie one-form difference
from the SAME constructed reference. -/
namespace YangMillsUniqueness.Geometry.OriginalPrincipalSmoothSourceDifference
noncomputable section
open Bundle Manifold Set Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

section JointCoordinates
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  {E : M→Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
private theorem hom_coordinates (p : M) (V : ∀ x : M,TangentSpace I x→L[ℝ] E x)
    {x : M} (hx : x∈(chartAt Domain p).source∩e.baseSet) :
    (((trivializationAt Domain (TangentSpace I) p).continuousLinearMap (RingHom.id ℝ) e)
      (⟨x,V x⟩ : TotalSpace (Domain→L[ℝ] MatrixFiber rank) (fun x=>TangentSpace I x→L[ℝ] E x))).2=
      SmoothOneFormLift.model (BundleOneFormCoordinates.coefficients e p V (chartAt Domain p x)) := by
  have h := SmoothOneFormLift.coordinates_lift e p (BundleOneFormCoordinates.coefficients e p V) hx
  rwa [BundleOneFormCoordinates.lift_coefficients e p V hx.1 hx.2] at h

private theorem joint_of_coefficients (p : M)
    (V : ℝ→∀ x : M,TangentSpace I x→L[ℝ] E x) (J : Set ℝ)
    (hV : ∀ n : Fin 4,ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain=>BundleOneFormCoordinates.coefficients e p (V z.1) z.2 n)
      (J×ˢSmoothBundleFrame.source e e p)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (Domain→L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
      (fun z : ℝ×M=>(⟨z.2,V z.1 z.2⟩ : TotalSpace (Domain→L[ℝ] MatrixFiber rank)
        (fun x=>TangentSpace I x→L[ℝ] E x))) (J×ˢ((chartAt Domain p).source∩e.baseSet)) := by
  let eh := (trivializationAt Domain (TangentSpace I) p).continuousLinearMap (RingHom.id ℝ) e
  have hm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain=>SmoothOneFormLift.model (BundleOneFormCoordinates.coefficients e p (V z.1) z.2))
      (J×ˢSmoothBundleFrame.source e e p) :=
    ContDiffOn.sum fun n _=>(ContinuousLinearMap.smulRightL ℝ Domain (MatrixFiber rank)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4=>ℝ) n)).contDiff.comp_contDiffOn (hV n)
  have hm' : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ Domain))
      (modelWithCornersSelf ℝ (Domain→L[ℝ] MatrixFiber rank)) (⊤ : ℕ∞)
      (fun z : ℝ×Domain=>SmoothOneFormLift.model (BundleOneFormCoordinates.coefficients e p (V z.1) z.2))
      (J×ˢSmoothBundleFrame.source e e p) := by
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact hm.contMDiffOn
  have hs : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ Domain)) (⊤ : ℕ∞)
      (fun z : ℝ×M=>(z.1,chartAt Domain p z.2)) (J×ˢ((chartAt Domain p).source∩e.baseSet)) :=
    contMDiffOn_fst.prodMk ((contMDiffOn_chart (x := p)).comp contMDiffOn_snd (fun _ hz=>hz.2.1))
  apply (eh.contMDiffOn_iff (show MapsTo
    (fun z : ℝ×M=>(⟨z.2,V z.1 z.2⟩ : TotalSpace (Domain→L[ℝ] MatrixFiber rank)
      (fun x=>TangentSpace I x→L[ℝ] E x)))
    (J×ˢ((chartAt Domain p).source∩e.baseSet)) eh.source from fun _ hz=>hz.2)).mpr
  refine ⟨contMDiffOn_snd,?_⟩
  apply (hm'.comp hs (fun z hz=>⟨hz.1,⟨z.2,⟨hz.2.1,hz.2.2,hz.2.2⟩,rfl⟩⟩)).congr
  intro z hz
  exact hom_coordinates e p (V z.1) hz.2
end JointCoordinates

variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "frames" => OriginalPrincipalReference.frame G c
local notation "datum" => OriginalPrincipalReference.frameData G c
local notation "omega" => OriginalPrincipalReferenceOneForm.form G c

/-- Full local geometric data of a GIVEN smooth principal connection.
The affine term is its actual logarithmic derivative, not a gauge/source
action or a compatibility law for the difference to be constructed. -/
structure Data (J : Set ℝ) where
  potential : ℝ→ι→∀ x : M,TangentSpace I x→L[ℝ] MatrixFiber rank
  lie : ∀ t∈J,∀ i : ι,∀ x∈c.baseSet i,∀ v : TangentSpace I x,potential t i x v∈G.lie
  affine : ∀ t∈J,∀ i j : ι,∀ x∈c.baseSet i∩c.baseSet j,
    potential t j x=PrincipalReferenceOneForm.pureForm datum i j x+
      (PrincipalReferenceOneForm.conjugation (G.mat (c.transition i j x))).comp (potential t i x)
  smooth : ∀ i : ι,∀ p : M,∀ n : Fin 4,ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z : ℝ×Domain=>potential z.1 i ((chartAt Domain p).symm z.2)
      (frame p ((chartAt Domain p).symm z.2) n))
    (J×ˢSmoothBundleFrame.source (frames i) (frames i) p)

variable {J : Set ℝ} (s : Data G c J)

private theorem reference_affine_at (i j : ι) {x : M} (hx : x∈c.baseSet i∩c.baseSet j) :
    omega j x=PrincipalReferenceOneForm.pureForm datum i j x+
      (PrincipalReferenceOneForm.conjugation (G.mat (c.transition i j x))).comp (omega i x) := by
  have hc := mem_chart_source Domain x
  have hs : chartAt Domain x x∈SmoothBundleFrame.source (frames i) (frames j) x :=
    ⟨x,⟨hc,hx.1,hx.2⟩,rfl⟩
  have he : omega j ((chartAt Domain x).symm (chartAt Domain x x))=
      PrincipalReferenceOneForm.pureForm datum i j ((chartAt Domain x).symm (chartAt Domain x x))+
      (PrincipalReferenceOneForm.conjugation (G.mat (c.transition i j ((chartAt Domain x).symm (chartAt Domain x x))))).comp
        (omega i ((chartAt Domain x).symm (chartAt Domain x x))) := by
    ext v
    exact OriginalPrincipalReferenceOneForm.affine G c i j x hs v
  exact Eq.mp (congrArg (fun z : M=>omega j z=PrincipalReferenceOneForm.pureForm datum i j z+
    (PrincipalReferenceOneForm.conjugation (G.mat (c.transition i j z))).comp (omega i z))
      ((chartAt Domain x).left_inv hc)) he

def difference (t : ℝ) (i : ι) (x : M) : TangentSpace I x→L[ℝ] MatrixFiber rank :=
  s.potential t i x-omega i x

/-- The actual inhomogeneous terms cancel, deriving homogeneous gluing. -/
theorem difference_change {t : ℝ} (ht : t∈J) (i j : ι) {x : M} (hx : x∈c.baseSet i∩c.baseSet j) :
    difference G c s t j x=
      (PrincipalReferenceOneForm.conjugation (G.mat (c.transition i j x))).comp (difference G c s t i x) := by
  ext v
  have ha := congrArg (fun F : TangentSpace I x→L[ℝ] MatrixFiber rank=>F v) (s.affine t ht i j x hx)
  have hr := congrArg (fun F : TangentSpace I x→L[ℝ] MatrixFiber rank=>F v) (reference_affine_at G c i j hx)
  change s.potential t j x v-omega j x v=_
  rw [ha,hr]
  simp only [add_apply,ContinuousLinearMap.comp_apply,difference,
    sub_apply,map_sub,add_sub_add_left_eq_sub]

/-- The index is used only to define a pointwise value. Its locality and
regularity are proved from genuine frames, not assumed for the selector. -/
def field (t : ℝ) (x : M) : TangentSpace I x→L[ℝ] AmbientFiber x :=
  ((frames (c.indexAt x)).symmL ℝ x).comp (difference G c s t (c.indexAt x) x)

/-- Every valid ORIGINAL frame gives the SAME actual pointwise field. -/
theorem field_coordinate {t : ℝ} (ht : t∈J) (i : ι) {x : M} (hx : x∈c.baseSet i)
    (v : TangentSpace I x) :
    (frames i).continuousLinearMapAt ℝ x (field G c s t x v)=difference G c s t i x v := by
  have hs := c.mem_baseSet_at x
  have he := BundleFrameLpTransport.frame_coordinate (frames (c.indexAt x)) (frames i) ⟨hs,hx⟩
    ((frames (c.indexAt x)).symmL ℝ x (difference G c s t (c.indexAt x) x v))
  rw [(frames (c.indexAt x)).continuousLinearMapAt_symmL hs] at he
  have hd := congrArg (fun F : TangentSpace I x→L[ℝ] MatrixFiber rank=>F v)
    (difference_change G c s ht (c.indexAt x) i ⟨hs,hx⟩)
  exact he.symm.trans (((OriginalPrincipalReference.frameData G c).action (c.indexAt x) i x ⟨hs,hx⟩ _).trans hd.symm)

/-- Exact local germ formula, before deriving any measurability. -/
theorem field_local {t : ℝ} (ht : t∈J) (i : ι) {x : M} (hx : x∈c.baseSet i) :
    field G c s t x=((frames i).symmL ℝ x).comp (difference G c s t i x) := by
  ext v
  exact ((frames i).symmL_continuousLinearMapAt hx (field G c s t x v)).symm.trans
    (congrArg ((frames i).symmL ℝ x) (field_coordinate G c s ht i hx v))

theorem field_coefficients {t : ℝ} (ht : t∈J) (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) (n : Fin 4) :
    BundleOneFormCoordinates.coefficients (frames i) p (field G c s t) y n=
      s.potential t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)-
        OriginalPrincipalReference.potential G c i p y n := by
  have hx := (SmoothBundleFrame.source_frames (frames i) (frames i) p hy).1
  exact (field_coordinate G c s ht i hx _).trans
    (congrArg (fun A : MatrixFiber rank=>s.potential t i ((chartAt Domain p).symm y)
      (frame p ((chartAt Domain p).symm y) n)-A) (OriginalPrincipalReferenceOneForm.coordinates G c i p hy n))

private theorem reference_lie (i : ι) {x : M} (hx : x∈c.baseSet i) (v : TangentSpace I x) :
    omega i x v∈G.lie := by
  have hc := mem_chart_source Domain x
  have hs : chartAt Domain x x∈SmoothBundleFrame.source (frames i) (frames i) x :=
    ⟨x,⟨hc,hx,hx⟩,rfl⟩
  rw [BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) x) hc v,map_sum]
  apply G.lie.sum_mem
  intro n _
  rw [map_smul]
  apply G.lie.smul_mem
  have he := OriginalPrincipalReferenceOneForm.coordinates G c i x hs n
  have he' : omega i x (frame x x n)=OriginalPrincipalReference.potential G c i x (chartAt Domain x x) n :=
    Eq.mp (congrArg (fun z : M=>omega i z (frame x z n)=
      OriginalPrincipalReference.potential G c i x (chartAt Domain x x) n) ((chartAt Domain x).left_inv hc)) he
  exact he'.symm ▸ OriginalPrincipalReference.potential_mem_lie G c i x hs n

local notation "canonicalPatches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "canonicalCenters" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "canonicalFrames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "label" => CocycleCanonicalFrames.frameIndex G c
local notation "canonicalData" => CocycleCanonicalFrames.frameData G c
local notation "partition" => CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber)

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)] in
private theorem parent_frame {x : M} (j : CocycleWeakFlowSetting.Index G c)
    (hj : x∈(canonicalPatches j).region) : x∈(canonicalFrames j).baseSet := by
  have hc := (canonicalPatches j).mem_region_iff.mp hj
  have hf := CompactBundleCover.frame_domain j hc.2
  rwa [(chartAt Domain (canonicalCenters j)).left_inv hc.1] at hf

/-- Actual global adjoint Lie membership of the constructed field. -/
theorem field_lie {t : ℝ} (ht : t∈J) (x : M) (v : TangentSpace I x) :
    field G c s t x v∈AdjointLieFiber.fiber G x := by
  obtain ⟨j,hj⟩ := CompactBundleCover.covers (rank := rank) (E := AmbientFiber) x
  have hf := parent_frame G c j hj
  apply (AdjointLieFiber.mem_iff G canonicalData j hf _).mpr
  change (frames (label j)).continuousLinearMapAt ℝ x (field G c s t x v)∈G.lie
  rw [field_coordinate G c s ht (label j) hf v]
  exact G.lie.sub_mem (s.lie t ht (label j) x hf v) (reference_lie G c (label j) hf v)

private theorem canonical_coefficients_smooth (j : CocycleWeakFlowSetting.Index G c) (n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain=>BundleOneFormCoordinates.coefficients (canonicalFrames j) (canonicalCenters j)
        (field G c s z.1) z.2 n) (J×ˢSmoothBundleFrame.source (canonicalFrames j) (canonicalFrames j) (canonicalCenters j)) := by
  have hr : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain=>PrincipalReferenceCoefficients.potential canonicalData partition j (canonicalCenters j) z.2 n)
      (J×ˢSmoothBundleFrame.source (canonicalFrames j) (canonicalFrames j) (canonicalCenters j)) :=
    (PrincipalReferenceSmooth.potential canonicalData partition
      (CompactReferenceDerivative.partition_frames (rank := rank) (E := AmbientFiber)) j (canonicalCenters j) n).comp
        contDiffOn_snd (fun _ hz=>hz.2)
  have h := (s.smooth (label j) (canonicalCenters j) n).sub hr
  apply h.congr
  rintro ⟨t,y⟩ hy
  exact (field_coefficients G c s hy.1 (label j) (canonicalCenters j) hy.2 n).trans
    (congrArg (fun A : MatrixFiber rank=>s.potential t (label j) ((chartAt Domain (canonicalCenters j)).symm y)
      (frame (canonicalCenters j) ((chartAt Domain (canonicalCenters j)).symm y) n)-A)
      (OriginalPrincipalReference.canonical_potential G c j (canonicalCenters j) y n))

/-- Genuine global spacetime Hom-bundle smoothness follows by the ACTUAL
canonical chart cover. No measurability of indexAt is used or assumed. -/
theorem field_joint (hJ : IsOpen J) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (Domain→L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
      (fun z : ℝ×M=>(⟨z.2,field G c s z.1 z.2⟩ : TotalSpace (Domain→L[ℝ] MatrixFiber rank)
        (fun x=>TangentSpace I x→L[ℝ] AmbientFiber x))) (J×ˢ(univ : Set M)) := by
  intro z hz
  obtain ⟨j,hj⟩ := CompactBundleCover.covers (rank := rank) (E := AmbientFiber) z.2
  have hf := parent_frame G c j hj
  have hc := (canonicalPatches j).region_source hj
  have hs := joint_of_coefficients (canonicalFrames j) (canonicalCenters j) (field G c s) J
    (canonical_coefficients_smooth G c s j)
  have hm := hs z ⟨hz.1,hc,hf⟩
  exact (hm.contMDiffAt ((hJ.prod ((chartAt Domain (canonicalCenters j)).open_source.inter
    (canonicalFrames j).open_baseSet)).mem_nhds ⟨hz.1,hc,hf⟩)).contMDiffWithinAt

end
end YangMillsUniqueness.Geometry.OriginalPrincipalSmoothSourceDifference
