import YangMillsUniqueness.Geometry.OriginalPrincipalSmoothSourceDifference
import YangMillsUniqueness.Geometry.PositiveTimeSmoothLieSource
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual time differentiation of the GIVEN original smooth connection.
The affine logarithmic term is time independent and disappears by a
proved derivative identity, not by a supplied tensor compatibility law. -/
namespace YangMillsUniqueness.Geometry.OriginalSmoothSourceVelocity
noncomputable section
open Bundle Manifold Set Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem closed_derivative_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Submodule ℝ V) (hW : IsClosed (W : Set V)) {f : ℝ→V} {v : V} {t : ℝ}
    (hf : HasDerivAt f v t) (hm : ∀ᶠ τ in 𝓝 t,f τ∈W) : v∈W := by
  apply hW.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hf)
  have ht : f t∈W := hW.mem_of_tendsto hf.continuousAt hm
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with τ hτ
  exact W.smul_mem _ (W.sub_mem hτ ht)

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
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hJ : IsOpen J)
local notation "frames" => OriginalPrincipalReference.frame G c
local notation "datum" => OriginalPrincipalReference.frameData G c
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c

include s hJ in
omit [T2Space M] [CompactSpace M] in
private theorem row_smooth_at {t : ℝ} (ht : t∈J) (i : ι) {x : M}
    (hx : x∈c.baseSet i) (n : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun τ=>s.potential τ i x (frame x x n)) t := by
  have hc := mem_chart_source Domain x
  have hs : chartAt Domain x x∈SmoothBundleFrame.source (frames i) (frames i) x :=
    ⟨x,⟨hc,hx,hx⟩,rfl⟩
  have hd := (s.smooth i x n).contDiffAt
    (show J×ˢSmoothBundleFrame.source (frames i) (frames i) x∈𝓝 (t,chartAt Domain x x) from
      (hJ.prod (SmoothBundleFrame.source_open (frames i) (frames i) x)).mem_nhds ⟨ht,hs⟩)
  have hp := hd.comp t (contDiffAt_id.prodMk (contDiffAt_const (c := chartAt Domain x x)))
  exact Eq.mp (congrArg (fun y : M=>ContDiffAt ℝ (⊤ : ℕ∞)
    (fun τ=>s.potential τ i y (frame x y n)) t) ((chartAt Domain x).left_inv hc)) hp

/-- The actual time derivative, reconstructed as a full tangent one-form
from its four genuine matrix coordinate derivatives. -/
def potentialVelocity (t : ℝ) (i : ι) (x : M) : TangentSpace I x→L[ℝ] MatrixFiber rank :=
  BundleCotangentMetric.form (trivializationAt Domain (TangentSpace I) x) x
    (fun n=>deriv (fun τ=>s.potential τ i x (frame x x n)) t)

include s hJ in
omit [T2Space M] [CompactSpace M] in
theorem potential_hasDerivAt {t : ℝ} (ht : t∈J) (i : ι) {x : M} (hx : x∈c.baseSet i)
    (v : TangentSpace I x) :
    HasDerivAt (fun τ=>s.potential τ i x v) (potentialVelocity G c s t i x v) t := by
  let e := trivializationAt Domain (TangentSpace I) x
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun n (_ : n∈Finset.univ)=>
    ((row_smooth_at G c s hJ ht i hx n).differentiableAt (by simp)).hasDerivAt.const_smul
      ((e.continuousLinearMapAt ℝ x v) n))
  change HasDerivAt (fun τ=>∑ n : Fin 4,(e.continuousLinearMapAt ℝ x v) n •
    s.potential τ i x (frame x x n)) _ t at hd
  have he : (fun τ=>∑ n : Fin 4,(e.continuousLinearMapAt ℝ x v) n •
      s.potential τ i x (frame x x n))=fun τ=>s.potential τ i x v := by
    funext τ
    have hp := congrArg (s.potential τ i x) (BundleCotangentMetric.frame_expand e (mem_chart_source Domain x) v)
    simpa only [map_sum,map_smul,ManifoldTangentMetric.frame,e] using hp.symm
  change HasDerivAt _ (BundleCotangentMetric.form e x
    (fun n=>deriv (fun τ=>s.potential τ i x (frame x x n)) t) v) t
  simpa only [he,BundleCotangentMetric.form_apply] using hd

include s hJ in
omit [T2Space M] [CompactSpace M] in
theorem potentialVelocity_lie {t : ℝ} (ht : t∈J) (i : ι) {x : M} (hx : x∈c.baseSet i)
    (v : TangentSpace I x) : potentialVelocity G c s t i x v∈G.lie := by
  apply closed_derivative_mem G.lie G.closed_lie (potential_hasDerivAt G c s hJ ht i hx v)
  filter_upwards [hJ.mem_nhds ht] with τ hτ
  exact s.lie τ hτ i x hx v

include s hJ in
omit [T2Space M] [CompactSpace M] in
/-- The literal derivative of the FULL principal affine connection law
is the homogeneous one-form law, with the actual proper transition. -/
theorem potentialVelocity_change {t : ℝ} (ht : t∈J) (i j : ι) {x : M}
    (hx : x∈c.baseSet i∩c.baseSet j) :
    potentialVelocity G c s t j x=
      (PrincipalReferenceOneForm.conjugation (G.mat (c.transition i j x))).comp
        (potentialVelocity G c s t i x) := by
  ext v
  let K := PrincipalReferenceOneForm.conjugation (G.mat (c.transition i j x))
  have hi := potential_hasDerivAt G c s hJ ht i hx.1 v
  have hj := potential_hasDerivAt G c s hJ ht j hx.2 v
  have hR := (hasDerivAt_const t (PrincipalReferenceOneForm.pureForm datum i j x v)).add
    (K.hasFDerivAt.comp_hasDerivAt t hi)
  have he : (fun τ=>s.potential τ j x v)=ᶠ[𝓝 t]
      fun τ=>PrincipalReferenceOneForm.pureForm datum i j x v+K (s.potential τ i x v) := by
    filter_upwards [hJ.mem_nhds ht] with τ hτ
    exact congrArg (fun F : TangentSpace I x→L[ℝ] MatrixFiber rank=>F v) (s.affine τ hτ i j x hx)
  simpa only [zero_add,K,ContinuousLinearMap.comp_apply] using hj.unique (hR.congr_of_eventuallyEq he)

/-- The genuine time derivative of the actual global difference. No
regularity of the pointwise chart selector is assumed. -/
def field (t : ℝ) (x : M) : TangentSpace I x→L[ℝ] AmbientFiber x :=
  ((frames (c.indexAt x)).symmL ℝ x).comp (potentialVelocity G c s t (c.indexAt x) x)

include s hJ in
omit [T2Space M] [CompactSpace M] in
theorem field_coordinate {t : ℝ} (ht : t∈J) (i : ι) {x : M} (hx : x∈c.baseSet i)
    (v : TangentSpace I x) :
    (frames i).continuousLinearMapAt ℝ x (field G c s t x v)=potentialVelocity G c s t i x v := by
  have hs := c.mem_baseSet_at x
  have he := BundleFrameLpTransport.frame_coordinate (frames (c.indexAt x)) (frames i) ⟨hs,hx⟩
    ((frames (c.indexAt x)).symmL ℝ x (potentialVelocity G c s t (c.indexAt x) x v))
  rw [(frames (c.indexAt x)).continuousLinearMapAt_symmL hs] at he
  have hd := congrArg (fun F : TangentSpace I x→L[ℝ] MatrixFiber rank=>F v)
    (potentialVelocity_change G c s hJ ht (c.indexAt x) i ⟨hs,hx⟩)
  exact he.symm.trans (((OriginalPrincipalReference.frameData G c).action (c.indexAt x) i x ⟨hs,hx⟩ _).trans hd.symm)

include s hJ in
theorem difference_hasDerivAt {t : ℝ} (ht : t∈J) (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun τ=>OriginalPrincipalSmoothSourceDifference.field G c s τ x v) (field G c s t x v) t := by
  let i := c.indexAt x
  have hd := (potential_hasDerivAt G c s hJ ht i (c.mem_baseSet_at x) v).sub_const
    (OriginalPrincipalReferenceOneForm.form G c i x v)
  exact ((frames i).symmL ℝ x).hasFDerivAt.comp_hasDerivAt t hd

include s hJ in
/-- The SAME global source derivative takes values in the actual adjoint Lie fiber. -/
theorem field_lie {t : ℝ} (ht : t∈J) (x : M) (v : TangentSpace I x) :
    field G c s t x v∈AdjointLieFiber.fiber (E := AmbientFiber) G x := by
  apply closed_derivative_mem (AdjointLieFiber.fiber (E := AmbientFiber) G x)
    (AdjointLieFiber.isClosed G x) (difference_hasDerivAt G c s hJ ht x v)
  filter_upwards [hJ.mem_nhds ht] with τ hτ
  exact OriginalPrincipalSmoothSourceDifference.field_lie G c s hτ x v

include s hJ in
omit [T2Space M] [CompactSpace M] in
private theorem field_coefficients_eq {t : ℝ} (ht : t∈J) (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) (n : Fin 4) :
    BundleOneFormCoordinates.coefficients (frames i) p (field G c s t) y n=
      fderiv ℝ (fun z : ℝ×Domain=>s.potential z.1 i ((chartAt Domain p).symm z.2)
        (frame p ((chartAt Domain p).symm z.2) n)) (t,y) (1,0) := by
  have hd := ((s.smooth i p n).contDiffAt
    ((hJ.prod (SmoothBundleFrame.source_open (frames i) (frames i) p)).mem_nhds
      (show (t,y)∈J×ˢSmoothBundleFrame.source (frames i) (frames i) p from ⟨ht,hy⟩))).differentiableAt (by simp)
  have hp := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have hx := (SmoothBundleFrame.source_frames (frames i) (frames i) p hy).1
  exact (field_coordinate G c s hJ ht i hx _).trans
    ((potential_hasDerivAt G c s hJ ht i hx (frame p ((chartAt Domain p).symm y) n)).unique hp)

include s hJ in
omit [T2Space M] [CompactSpace M] in
private theorem field_coefficients_smooth (i : ι) (p : M) (n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain=>BundleOneFormCoordinates.coefficients (frames i) p (field G c s z.1) z.2 n)
      (J×ˢSmoothBundleFrame.source (frames i) (frames i) p) := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ×Domain=>fderiv ℝ (fun z : ℝ×Domain=>s.potential z.1 i ((chartAt Domain p).symm z.2)
        (frame p ((chartAt Domain p).symm z.2) n)) w (1,0))
      (J×ˢSmoothBundleFrame.source (frames i) (frames i) p) := by
    intro z hz
    have hs := (s.smooth i p n).contDiffAt
      ((hJ.prod (SmoothBundleFrame.source_open (frames i) (frames i) p)).mem_nhds hz)
    exact ((hs.fderiv_right (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  apply hd.congr
  intro z hz
  exact field_coefficients_eq G c s hJ hz.1 i p hz.2 n

include s hJ in
omit [T2Space M] [CompactSpace M] in
/-- Genuine global spacetime Hom smoothness of the SAME source velocity,
proved in valid original frames, with no selector-regularity premise. -/
theorem field_joint : PositiveTimeSmoothLieSource.JointField G c (field G c s) J := by
  intro z hz
  let i := c.indexAt z.2
  have hf := c.mem_baseSet_at z.2
  have hc := mem_chart_source Domain z.2
  have hs := joint_of_coefficients (frames i) z.2 (field G c s) J
    (field_coefficients_smooth G c s hJ i z.2)
  have hm := hs z ⟨hz.1,hc,hf⟩
  exact (hm.contMDiffAt ((hJ.prod ((chartAt Domain z.2).open_source.inter
    (frames i).open_baseSet)).mem_nhds ⟨hz.1,hc,hf⟩)).contMDiffWithinAt

/-- The actual positive-time velocity as a genuine global smooth Lie test.
Zero extension asserts no endpoint or outside-interval time smoothness. -/
def test (t : ℝ) : CocycleWeakFlowSetting.Test G c :=
  PositiveTimeSmoothLieSource.source G c (field G c s) J (field_joint G c s hJ)
    (fun _t ht=>field_lie G c s hJ ht) t

theorem test_value {t : ℝ} (ht : t∈J) : (test G c s hJ t).oneForm=field G c s t :=
  PositiveTimeSmoothLieSource.source_value G c (field G c s) J (field_joint G c s hJ)
    (fun _t ht=>field_lie G c s hJ ht) ht

/-- The constructed genuine velocity test differentiates the SAME full
source difference at every point and every tangent vector. -/
theorem test_hasDerivAt {t : ℝ} (ht : t∈J) (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun τ=>OriginalPrincipalSmoothSourceDifference.field G c s τ x v)
      ((test G c s hJ t).oneForm x v) t := by
  rw [test_value G c s hJ ht]
  exact difference_hasDerivAt G c s hJ ht x v

/-- Exact original coefficients of the SAME velocity test are the actual
joint source-potential time derivatives, with the fixed reference derivative zero. -/
theorem test_coefficients_eq {t : ℝ} (ht : t∈J) (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) (n : Fin 4) :
    BundleOneFormCoordinates.coefficients (frames i) p (test G c s hJ t).oneForm y n=
      fderiv ℝ (fun z : ℝ×Domain=>s.potential z.1 i ((chartAt Domain p).symm z.2)
        (frame p ((chartAt Domain p).symm z.2) n)) (t,y) (1,0) := by
  rw [test_value G c s hJ ht]
  exact field_coefficients_eq G c s hJ ht i p hy n

theorem test_joint : GlobalSmoothSourceLocalization.Joint G c (test G c s hJ) J :=
  PositiveTimeSmoothLieSource.source_joint G c (field G c s) J (field_joint G c s hJ)
    (fun _t ht=>field_lie G c s hJ ht)

end
end YangMillsUniqueness.Geometry.OriginalSmoothSourceVelocity
