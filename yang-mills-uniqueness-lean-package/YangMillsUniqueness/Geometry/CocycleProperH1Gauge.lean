import YangMillsUniqueness.Geometry.GeometricPhysicalConnectionOverlap
import YangMillsUniqueness.Geometry.AESectionClass
import YangMillsUniqueness.Geometry.AESectionGluing
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
import YangMillsUniqueness.Geometry.PrincipalSobolevGaugeChartTransport

/-! Genuine proper H1 gauge ZERO-FORMS: actual AE sections of the
constructed matrix adjoint bundle, and native weak H1 principal-frame
classes. No connection, smooth orbit, PDE or affine equation is a field. -/
namespace YangMillsUniqueness.Geometry.CocycleProperH1Gauge
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem onDomain_ext {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
    {G : ClosedMatrixGroup rank} (hU : IsOpen U) (Q R : ChartSobolevGauge.OnDomain G U)
    (hv : Q.value.val=R.value.val) : Q=R := by
  cases Q with
  | mk q D hD =>
    cases R with
    | mk r E hE =>
      have hqr : q=r := Subtype.ext hv
      subst r
      have hDE := LocalWeakGradientUniqueness.weakGradient_unique hU q.val D E hD hE
      subst E
      rfl

private theorem conjugate_group_iff {rank : ℕ} (G : ClosedMatrixGroup rank)
    {K : MatrixFiber rank} (hK : K∈G.carrier) (q : MatrixFiber rank) :
    ClosedMatrixGroup.conjugate K q∈G.carrier ↔ q∈G.carrier := by
  constructor
  · intro h
    have hm := G.mul_mem (G.mul_mem (G.transpose_mem hK) h) hK
    have he : MatrixFiber.transpose K*ClosedMatrixGroup.conjugate K q*K=q := by
      unfold ClosedMatrixGroup.conjugate
      calc
        _ = (MatrixFiber.transpose K*K)*q*(MatrixFiber.transpose K*K) := by noncomm_ring
        _ = q := by rw [G.left_inverse hK,one_mul,mul_one]
    rwa [he] at hm
  · intro h
    exact G.mul_mem (G.mul_mem hK h) (G.transpose_mem hK)

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => Index G c
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "μ" => RiemannianVolume.volume (M := M)
local notation "datum" => CocycleCanonicalFrames.frameData G c

abbrev Native (i : J) := ChartSobolevGauge.OnDomain G (patches i).U
abbrev Classes := AESectionClass.Space μ AmbientFiber

def localSection (i : J) (Q : Native G c i) (x : M) : AmbientFiber x :=
  (frames i).symmL ℝ x (Q.value.val (chartAt Domain (centers i) x))

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem frame_domain (i : J) {x : M} (hx : x∈(patches i).region) : x∈(frames i).baseSet := by
  have hx' := (patches i).mem_region_iff.mp hx
  have hf := CompactBundleCover.frame_domain (rank := rank) (E := AmbientFiber) i hx'.2
  rwa [(chartAt Domain (centers i)).left_inv hx'.1] at hf

/-- Properness in the actual associated matrix fiber. -/
def IsProper (x : M) (q : AmbientFiber x) : Prop := (show MatrixFiber rank from q)∈G.carrier

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem frame_proper_iff (i : J) {x : M} (hx : x∈(frames i).baseSet) (q : AmbientFiber x) :
    (frames i).continuousLinearMapAt ℝ x q∈G.carrier ↔ IsProper G c x q := by
  change (trivializationAt (MatrixFiber rank) AmbientFiber i.val).continuousLinearMapAt ℝ x q∈G.carrier ↔ _
  rw [(CocycleAdjointBundles.ambientCore G c).trivializationAt_continuousLinearMapAt hx]
  exact conjugate_group_iff G (G.mat_mem (c.transition (c.indexAt x) (c.indexAt i.val) x)) q

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem localSection_coordinates (i : J) (Q : Native G c i) {x : M} (hx : x∈(patches i).region) :
    (frames i).continuousLinearMapAt ℝ x (localSection G c i Q x)=Q.value.val (chartAt Domain (centers i) x) :=
  (frames i).continuousLinearMapAt_symmL (frame_domain G c i hx) _

theorem localSection_injective (i : J) (Q R : Native G c i)
    (h : ∀ᵐ x ∂(μ).restrict (patches i).region,localSection G c i Q x=localSection G c i R x) : Q=R := by
  apply onDomain_ext (patches i).open_patch Q R
  apply Lp.ext
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp h,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  have hx := (patches i).mem_region_iff.mpr ⟨(chartAt Domain (centers i)).map_target ((patches i).patch_target hy),
    by rwa [(chartAt Domain (centers i)).right_inv ((patches i).patch_target hy)]⟩
  have hc := congrArg ((frames i).continuousLinearMapAt ℝ ((chartAt Domain (centers i)).symm y)) he
  rw [localSection_coordinates G c i Q hx,localSection_coordinates G c i R hx,
    (chartAt Domain (centers i)).right_inv ((patches i).patch_target hy)] at hc
  exact hc

def HasLocalH1 (A : ∀ x : M,AmbientFiber x) : Prop :=
  ∀ i : J,∃ Q : Native G c i,∀ᵐ x ∂(μ).restrict (patches i).region,A x=localSection G c i Q x

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem hasLocalH1_congr {A B : ∀ x : M,AmbientFiber x} (he : ∀ᵐ x ∂μ,A x=B x)
    (hA : HasLocalH1 G c A) : HasLocalH1 G c B := by
  intro i
  obtain ⟨Q,hQ⟩ := hA i
  refine ⟨Q,?_⟩
  filter_upwards [ae_restrict_of_ae he,hQ] with x he hq
  exact he.symm.trans hq

/-- An actual global matrix-bundle section class, with proper-group
native H1 regularity. It is not a family of local flow/source equations. -/
def Space := {A : Classes G c // HasLocalH1 G c (AESectionClass.representative μ AmbientFiber A)}

abbrev representative (A : Space G c) := AESectionClass.representative μ AmbientFiber A.val

def localGauge (A : Space G c) (i : J) : Native G c i := Classical.choose (A.property i)

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem localGauge_section (A : Space G c) (i : J) :
    ∀ᵐ x ∂(μ).restrict (patches i).region,representative G c A x=localSection G c i (localGauge G c A i) x :=
  Classical.choose_spec (A.property i)

def coordinates (A : Space G c) (i : J) (y : Domain) : MatrixFiber rank :=
  (frames i).continuousLinearMapAt ℝ ((chartAt Domain (centers i)).symm y)
    (representative G c A ((chartAt Domain (centers i)).symm y))

theorem localGauge_value_ae (A : Space G c) (i : J) :
    (localGauge G c A i).value.val =ᵐ[domainMeasure (patches i).U] coordinates G c A i := by
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp (localGauge_section G c A i),
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  have hx := (patches i).mem_region_iff.mpr ⟨(chartAt Domain (centers i)).map_target ((patches i).patch_target hy),
    by rwa [(chartAt Domain (centers i)).right_inv ((patches i).patch_target hy)]⟩
  have hc := congrArg ((frames i).continuousLinearMapAt ℝ ((chartAt Domain (centers i)).symm y)) he
  rw [localSection_coordinates G c i (localGauge G c A i) hx,
    (chartAt Domain (centers i)).right_inv ((patches i).patch_target hy)] at hc
  exact hc.symm

theorem coordinates_weak_gradient (A : Space G c) (i : J) : WeakGradient (patches i).U
    (coordinates G c A i) (localGauge G c A i).derivative :=
  SmoothWeakGradient.weakGradient_congr (localGauge G c A i).weak_gradient
    (localGauge_value_ae G c A i) (EventuallyEq.refl _ _)

theorem representative_proper (A : Space G c) : ∀ᵐ x ∂μ,IsProper G c x (representative G c A x) := by
  have hi (i : J) : ∀ᵐ x ∂μ,x∈(patches i).region → IsProper G c x (representative G c A x) := by
    apply (ae_restrict_iff' (patches i).region_open.measurableSet).mp
    filter_upwards [localGauge_section G c A i,
      (RiemannianPatchAE.forward_quasi (patches i)).ae (localGauge G c A i).value.property,
      ae_restrict_mem (patches i).region_open.measurableSet] with x he hq hx
    apply (frame_proper_iff G c i (frame_domain G c i hx) _).mp
    rw [he,localSection_coordinates G c i (localGauge G c A i) hx]
    rwa [RiemannianPatchAE.forward_eq (centers i) ((patches i).region_source hx)] at hq
  filter_upwards [ae_all_iff.mpr hi] with x hx
  obtain ⟨i,hi⟩ := CompactBundleCover.covers (rank := rank) (E := AmbientFiber) x
  exact hx i hi

def ofSection (A : ∀ x : M,AmbientFiber x) (hA : HasLocalH1 G c A) : Space G c :=
  ⟨AESectionClass.mk μ AmbientFiber A,hasLocalH1_congr G c
    ((AESectionClass.representative_mk μ AmbientFiber A).mono fun _ he => he.symm) hA⟩

def Compatible (Q : ∀ i : J,Native G c i) : Prop :=
  ∀ i j,∀ᵐ x ∂(μ).restrict ((patches i).region∩(patches j).region),
    (Q i).value.val (chartAt Domain (centers i) x)=
      (datum).transition j i x*(Q j).value.val (chartAt Domain (centers j) x)*
        MatrixFiber.transpose ((datum).transition j i x)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem sections_eq_iff (Q : ∀ i : J,Native G c i) (i j : J) {x : M}
    (hi : x∈(patches i).region) (hj : x∈(patches j).region) :
    localSection G c i (Q i) x=localSection G c j (Q j) x ↔
      (Q i).value.val (chartAt Domain (centers i) x)=
        (datum).transition j i x*(Q j).value.val (chartAt Domain (centers j) x)*
          MatrixFiber.transpose ((datum).transition j i x) := by
  have he := BundleFrameLpTransport.frame_coordinate (frames j) (frames i)
    ⟨frame_domain G c j hj,frame_domain G c i hi⟩ (localSection G c j (Q j) x)
  rw [localSection_coordinates G c j (Q j) hj,(datum).action j i x
    ⟨frame_domain G c j hj,frame_domain G c i hi⟩] at he
  constructor
  · intro h
    exact (localSection_coordinates G c i (Q i) hi).symm.trans
      ((congrArg ((frames i).continuousLinearMapAt ℝ x) h).trans he.symm)
  · intro h
    have hh : (frames i).continuousLinearMapAt ℝ x (localSection G c i (Q i) x)=
        (frames i).continuousLinearMapAt ℝ x (localSection G c j (Q j) x) :=
      (localSection_coordinates G c i (Q i) hi).trans (h.trans he)
    have hs := congrArg ((frames i).symmL ℝ x) hh
    simpa only [(frames i).symmL_continuousLinearMapAt (frame_domain G c i hi)] using hs

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem localGauge_compatible (A : Space G c) : Compatible G c (localGauge G c A) := by
  intro i j
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left :
      (patches i).region∩(patches j).region⊆(patches i).region) (localGauge_section G c A i),
    ae_restrict_of_ae_restrict_of_subset (inter_subset_right :
      (patches i).region∩(patches j).region⊆(patches j).region) (localGauge_section G c A j),
    ae_restrict_mem ((patches i).region_open.inter (patches j).region_open).measurableSet] with x hi hj hx
  exact (sections_eq_iff G c (localGauge G c A) i j hx.1 hx.2).mp (hi.symm.trans hj)

def Atlas := {Q : ∀ i : J,Native G c i // Compatible G c Q}

def localize (A : Space G c) : Atlas G c := ⟨localGauge G c A,localGauge_compatible G c A⟩

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem atlas_sections_agree (Q : Atlas G c) (i j : J) :
    ∀ᵐ x ∂(μ).restrict ((patches i).region∩(patches j).region),
      localSection G c i (Q.val i) x=localSection G c j (Q.val j) x := by
  filter_upwards [Q.property i j,
    ae_restrict_mem ((patches i).region_open.inter (patches j).region_open).measurableSet] with x he hx
  exact (sections_eq_iff G c Q.val i j hx.1 hx.2).mpr he

def glued (Q : Atlas G c) (x : M) : AmbientFiber x :=
  AESectionGluing.glue (fun i : J => (patches i).region)
    (CompactBundleCover.covers (rank := rank) (E := AmbientFiber)) (fun i => localSection G c i (Q.val i)) x

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem glued_section (Q : Atlas G c) (i : J) :
    ∀ᵐ x ∂(μ).restrict (patches i).region,glued G c Q x=localSection G c i (Q.val i) x :=
  AESectionGluing.glue_ae μ (fun i : J => (patches i).region) (fun i => (patches i).region_open.measurableSet)
    (CompactBundleCover.covers (rank := rank) (E := AmbientFiber)) (fun i => localSection G c i (Q.val i))
    (atlas_sections_agree G c Q) i

def ofAtlas (Q : Atlas G c) : Space G c :=
  ⟨AESectionClass.mk μ AmbientFiber (glued G c Q),hasLocalH1_congr G c
    ((AESectionClass.representative_mk μ AmbientFiber (glued G c Q)).mono fun _ he => he.symm) (fun i => ⟨Q.val i,glued_section G c Q i⟩)⟩

theorem localGauge_ofAtlas (Q : Atlas G c) (i : J) : localGauge G c (ofAtlas G c Q) i=Q.val i := by
  apply localSection_injective G c i
  filter_upwards [localGauge_section G c (ofAtlas G c Q) i,
    ae_restrict_of_ae (AESectionClass.representative_mk μ AmbientFiber (glued G c Q)),glued_section G c Q i] with x hl he hq
  exact hl.symm.trans (he.trans hq)

theorem localize_ofAtlas (Q : Atlas G c) : localize G c (ofAtlas G c Q)=Q := by
  apply Subtype.ext
  funext i
  exact localGauge_ofAtlas G c Q i

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem ofAtlas_localize (A : Space G c) : ofAtlas G c (localize G c A)=A := by
  apply Subtype.ext
  change AESectionClass.mk μ AmbientFiber (glued G c (localize G c A))=A.val
  rw [←AESectionClass.mk_representative μ AmbientFiber A.val]
  apply (AESectionClass.mk_eq_iff μ AmbientFiber _ _).mpr
  exact (AESectionGluing.unique μ (fun i : J => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) (CompactBundleCover.covers (rank := rank) (E := AmbientFiber))
    (fun i => localSection G c i (localGauge G c A i)) (localGauge_section G c A)).mono fun _ he => he.symm

/-- Faithful localization and gluing of one global proper H1 gauge
zero-form and its actual native weak classes, with principal conjugation. -/
def equivalence : Space G c ≃ Atlas G c where
  toFun := localize G c
  invFun := ofAtlas G c
  left_inv := ofAtlas_localize G c
  right_inv := localize_ofAtlas G c

section ChartTransport
variable {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)

/-- Principal coherence is derived from ONE actual global section,
on the actual overlap domain, without a supplied compatibility premise. -/
theorem localGauge_overlap_ae (A : Space G c) : ∀ᵐ x ∂domainMeasure o.U,
    (localGauge G c A i).value.val (o.leftChart x)=
      GeometricPhysicalConnectionOverlap.transition G c o x*
        (localGauge G c A j).value.val (o.rightChart x)*
          MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x) := by
  have hh := ae_restrict_of_ae_restrict_of_subset
    (show BundleOverlapRegion.region o⊆(patches i).region∩(patches j).region from
      fun _ hx => ⟨BundleOverlapRegion.region_left o hx,BundleOverlapRegion.region_right o hx⟩)
    (localGauge_compatible G c A i j)
  filter_upwards [(RiemannianPatchAE.ae_iff (BundleOverlapRegion.patch o)).mp hh,
    ae_restrict_mem o.open_patch.measurableSet] with x he hx
  have hL := o.left_agrees (o.compact_left (o.patch_compact hx))
  have hR := o.right_agrees (o.compact_right (o.patch_compact hx))
  change o.leftChart x=chartAt Domain (centers i) ((chartAt Domain o.center).symm x) at hL
  change o.rightChart x=chartAt Domain (centers j) ((chartAt Domain o.center).symm x) at hR
  rw [hL,hR]
  exact he

variable (y : Domain) {bL bR : Domain} {rL rR : ℝ}
  (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hrL : 0<rL) (hrR : 0<rR)
local notation "e" => BundleOverlapBallRefinement.window o y bL bR rL rR d
local notation "hL" => BundleOverlapBallRefinement.left_image o y bL bR rL rR d
local notation "ν" => domainMeasure (ball y d.radius)

def leftPull (A : Space G c) : SobolevGroupGauge.Data G y d.radius :=
  let Q := localGauge G c A i
  let R := OpenBallGroupGauge.data G hBL Q.value.val Q.derivative Q.weak_gradient Q.value.property
  let P := ChartSobolevGauge.pull (e).leftWindow hL hrL R
  ⟨P.value,P.derivative,P.weak_gradient⟩

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem leftPull_value_ae (A : Space G c) : (leftPull G c o y d hBL hrL A).value.val =ᵐ[ν]
    fun x => (localGauge G c A i).value.val (o.leftChart x) := by
  let Q := localGauge G c A i
  let R := OpenBallGroupGauge.data G hBL Q.value.val Q.derivative Q.weak_gradient Q.value.property
  filter_upwards [ChartSobolevGauge.pull_value_ae (e).leftWindow hL hrL R,
    (NonlinearChartRestriction.quasiFrom (e).leftWindow (NonlinearChartSobolev.image_measure_le (e).leftWindow hL)).ae
      (OpenBallGroupGauge.value_ae G hBL Q.value.val Q.derivative Q.weak_gradient Q.value.property),
    ae_restrict_mem isOpen_ball.measurableSet] with x hp hr hx
  change (leftPull G c o y d hBL hrL A).value.val x=_ at hp
  change R.value.val (NonlinearChartMeasure.point (e).leftWindow.chart x)=_ at hr
  rw [hp,hr,NonlinearChartMeasure.point_eq _ ((e).leftWindow.patch_source hx)]
  rfl

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem leftPull_derivative_ae (A : Space G c) : (leftPull G c o y d hBL hrL A).derivative =ᵐ[ν]
    fun x => NonlinearChartDifferential.action (fderiv ℝ o.leftChart x)
      ((localGauge G c A i).derivative (o.leftChart x)) := by
  let Q := localGauge G c A i
  let R := OpenBallGroupGauge.data G hBL Q.value.val Q.derivative Q.weak_gradient Q.value.property
  filter_upwards [ChartSobolevGauge.pull_derivative_ae (e).leftWindow hL hrL R,
    (NonlinearChartRestriction.quasiFrom (e).leftWindow (NonlinearChartSobolev.image_measure_le (e).leftWindow hL)).ae
      (OpenBallGroupGauge.derivative_ae G hBL Q.value.val Q.derivative Q.weak_gradient Q.value.property),
    ae_restrict_mem isOpen_ball.measurableSet] with x hp hr hx
  change (leftPull G c o y d hBL hrL A).derivative x=_ at hp
  change R.derivative (NonlinearChartMeasure.point (e).leftWindow.chart x)=_ at hr
  rw [hp,hr,NonlinearChartMeasure.point_eq _ ((e).leftWindow.patch_source hx)]
  rfl

theorem common_value_eq (A : Space G c) :
    (leftPull G c o y d hBL hrL A).value.val=
      (PrincipalSobolevGaugeChartTransport.conjugated G c o y d hBR hrR (localGauge G c A j)).value.val := by
  apply Lp.ext
  filter_upwards [leftPull_value_ae G c o y d hBL hrL A,
    PrincipalSobolevGaugeChartTransport.conjugated_value_ae G c o y d hBR hrR (localGauge G c A j),
    OpenBallRestriction.transfer_ae (BundleOverlapBallRefinement.window_subset o y bL bR rL rR d)
      (localGauge_overlap_ae G c o A)] with x hl hr he
  exact hl.trans (he.trans hr.symm)

theorem common_gradient_eq (A : Space G c) :
    (leftPull G c o y d hBL hrL A).derivative=
      (PrincipalSobolevGaugeChartTransport.conjugated G c o y d hBR hrR (localGauge G c A j)).derivative := by
  apply LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball (leftPull G c o y d hBL hrL A).value.val
  · exact (leftPull G c o y d hBL hrL A).weak_gradient
  · rw [common_value_eq G c o y d hBL hBR hrL hrR A]
    exact (PrincipalSobolevGaugeChartTransport.conjugated G c o y d hBR hrR (localGauge G c A j)).weak_gradient

include hBL hBR hrL hrR in
/-- The SAME global gauge has the genuine full principal/chart weak
derivative law. The source Jacobian and BOTH frame derivative terms are
retained, with no derivative-compatibility assumption. -/
theorem common_gradient_ae (A : Space G c) : ∀ᵐ x ∂ν,∀ a : Fin 4,
    NonlinearChartDifferential.action (fderiv ℝ o.leftChart x)
      ((localGauge G c A i).derivative (o.leftChart x)) a=
      fderiv ℝ (GeometricPhysicalConnectionOverlap.transition G c o) x (EuclideanSpace.single a 1)*
        (localGauge G c A j).value.val (o.rightChart x)*
          MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x)+
      GeometricPhysicalConnectionOverlap.transition G c o x*
        NonlinearChartDifferential.action (fderiv ℝ o.rightChart x)
          ((localGauge G c A j).derivative (o.rightChart x)) a*
            MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x)+
      GeometricPhysicalConnectionOverlap.transition G c o x*(localGauge G c A j).value.val (o.rightChart x)*
        MatrixFiber.transpose (fderiv ℝ (GeometricPhysicalConnectionOverlap.transition G c o) x (EuclideanSpace.single a 1)) := by
  filter_upwards [PrincipalSobolevGaugeChartTransport.conjugated_derivative_ae G c o y d hBR hrR (localGauge G c A j),
    leftPull_derivative_ae G c o y d hBL hrL A] with x hx hl
  intro a
  exact (congrArg (fun Z : CoefficientFiber rank => Z a) hl).symm.trans
    ((congrArg (fun D : Lp (CoefficientFiber rank) 2 ν => D x a)
      (common_gradient_eq G c o y d hBL hBR hrL hrR A)).trans (hx a))

end ChartTransport

end
end YangMillsUniqueness.Geometry.CocycleProperH1Gauge
