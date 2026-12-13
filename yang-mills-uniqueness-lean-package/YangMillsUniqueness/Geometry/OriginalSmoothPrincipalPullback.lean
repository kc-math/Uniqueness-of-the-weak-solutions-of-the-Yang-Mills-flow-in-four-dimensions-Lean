import YangMillsUniqueness.Geometry.OriginalPrincipalSmoothSourceDifference
import YangMillsUniqueness.Geometry.PrincipalGaugeSmoothRealization
import YangMillsUniqueness.Geometry.PrincipalAtlasH1LocalTransport
import YangMillsUniqueness.Geometry.MatrixRightLogarithm
import YangMillsUniqueness.Geometry.CocycleLieFiberRange

/-! The full ORIGINAL smooth principal pullback connection is constructed
from its actual smooth automorphism and actual source. All derivative,
proper-Lie and affine identities are derived, not assumed. -/
namespace YangMillsUniqueness.Geometry.OriginalSmoothPrincipalPullback
noncomputable section
open Bundle Manifold Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem derivative_conjugate {rank : ℕ} {K Q : Domain→MatrixFiber rank} {y : Domain}
    (hK : DifferentiableAt ℝ K y) (hQ : DifferentiableAt ℝ Q y) (v : Domain) :
    fderiv ℝ (fun z=>K z*Q z*MatrixFiber.transpose (K z)) y v=
      fderiv ℝ K y v*Q y*MatrixFiber.transpose (K y)+
      K y*fderiv ℝ Q y v*MatrixFiber.transpose (K y)+
      K y*Q y*MatrixFiber.transpose (fderiv ℝ K y v) := by
  have hKt : DifferentiableAt ℝ (fun z=>MatrixFiber.transpose (K z)) y :=
    MatrixFiber.transposeL.differentiableAt.comp y hK
  have he := MatrixRightLogarithm.derivative_mul (f := fun z=>K z*Q z)
    (g := fun z=>MatrixFiber.transpose (K z)) (hK.mul hQ) hKt v
  rw [MatrixRightLogarithm.derivative_mul hK hQ,MatrixRightLogarithm.derivative_transpose hK] at he
  exact he.trans (by noncomm_ring)

private theorem inverse_derivative {rank : ℕ} (G : ClosedMatrixGroup rank)
    {K : Domain→MatrixFiber rank} {y : Domain} (hK : DifferentiableAt ℝ K y)
    (hm : ∀ᶠ z in 𝓝 y,K z∈G.carrier) (v : Domain) :
    MatrixFiber.transpose (fderiv ℝ K y v)=
      -(MatrixFiber.transpose (K y)*fderiv ℝ K y v*MatrixFiber.transpose (K y)) := by
  have hp := MatrixRightLogarithm.orthogonality_derivative G hK hm v
  have hy : K y∈G.carrier :=
    show y∈{z | K z∈G.carrier} from mem_of_mem_nhds hm
  have he := congrArg (fun z : MatrixFiber rank=>MatrixFiber.transpose (K y)*z) hp
  simp only [mul_add,←mul_assoc,G.left_inverse hy,one_mul,mul_zero] at he
  exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using he)

private theorem left_log_mem {rank : ℕ} (G : ClosedMatrixGroup rank)
    {Q : Domain→MatrixFiber rank} {y : Domain} (hQ : DifferentiableAt ℝ Q y)
    (hm : ∀ᶠ z in 𝓝 y,Q z∈G.carrier) (v : Domain) :
    MatrixFiber.transpose (Q y)*fderiv ℝ Q y v∈G.lie := by
  have hy : Q y∈G.carrier :=
    show y∈{z | Q z∈G.carrier} from mem_of_mem_nhds hm
  have hl := G.conjugate_mem (G.transpose_mem hy) (MatrixRightLogarithm.mem_lie G hQ hm v)
  simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose,mul_assoc,G.left_inverse hy,mul_one] using hl

private theorem pullback_covariance {R : Type*} [Ring R]
    (K Ki dK dKi q qi dq A : R) (hK : Ki*K=1) (hKi : K*Ki=1) (hq : qi*q=1)
    (hd : dKi=-(Ki*dK*Ki)) :
    (K*qi*Ki)*(-dK*Ki+K*A*Ki)*(K*q*Ki)+
      (K*qi*Ki)*(dK*q*Ki+K*dq*Ki+K*q*dKi)=
        -dK*Ki+K*(qi*A*q+qi*dq)*Ki := by
  have hc (X : R) : Ki*(K*X)=X := by rw [←mul_assoc,hK,one_mul]
  have hc' (X : R) : K*(Ki*X)=X := by rw [←mul_assoc,hKi,one_mul]
  have hq' (X : R) : qi*(q*X)=X := by rw [←mul_assoc,hq,one_mul]
  rw [hd]
  simp only [mul_add,add_mul,mul_neg,neg_mul,mul_assoc,hc,hc',hq']
  abel

private theorem undo_pullback {R : Type*} [Ring R] (q qi dq A : R) (h : q*qi=1) :
    q*(qi*A*q+qi*dq)*qi-dq*qi=A := by
  calc
    q*(qi*A*q+qi*dq)*qi-dq*qi=(q*qi)*A*(q*qi)+(q*qi)*dq*qi-dq*qi := by noncomm_ring
    _=A := by rw [h];noncomm_ring

variable {rank : ℕ} {M Z ι : Type*}
  [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "frames" => OriginalPrincipalReference.frame G c
local notation "datum" => OriginalPrincipalReference.frameData G c
variable (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : PrincipalGaugeSmoothRealization.Smooth G proj d F)

def value (i : ι) (x : M) : MatrixFiber rank := PrincipalGaugeSmoothRealization.coefficient G proj d F i x

def coordinate (i : ι) (p : M) (y : Domain) : MatrixFiber rank := value G proj d F i ((chartAt Domain p).symm y)

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)] in
private theorem source_left {i j : ι} {p : M} {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames j) p) :
    y∈SmoothBundleFrame.source (frames i) (frames i) p := by
  obtain ⟨x,⟨hx,hi,_hj⟩,he⟩ := hy
  exact ⟨x,⟨hx,hi,hi⟩,he⟩

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)] in
private theorem source_right {i j : ι} {p : M} {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames j) p) :
    y∈SmoothBundleFrame.source (frames j) (frames j) p := by
  obtain ⟨x,⟨hx,_hi,hj⟩,he⟩ := hy
  exact ⟨x,⟨hx,hj,hj⟩,he⟩

omit [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M=>TangentSpace I x)] in
include hF in
theorem coordinate_smooth (i : ι) (p : M) : ContDiffOn ℝ (⊤ : ℕ∞) (coordinate G proj d F i p)
    (SmoothBundleFrame.source (frames i) (frames i) p) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (hF i).comp ((contMDiffOn_chart_symm (x := p)).mono
    (SmoothBundleFrame.source_target (frames i) (frames i) p))
    (fun _ hy=>(SmoothBundleFrame.source_frames (frames i) (frames i) p hy).1)

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)] in
private theorem coordinate_group (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) : coordinate G proj d F i p y∈G.carrier := by
  rw [coordinate,value,PrincipalGaugeSmoothRealization.coefficient_eq G proj d F i
    (SmoothBundleFrame.source_frames (frames i) (frames i) p hy).1]
  exact G.mat_mem _

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)] in
private theorem coordinate_group_eventually (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) :
    ∀ᶠ z in 𝓝 y,coordinate G proj d F i p z∈G.carrier :=
  Filter.Eventually.mono ((SmoothBundleFrame.source_open (frames i) (frames i) p).mem_nhds hy)
    (fun _ hz=>coordinate_group G proj d F i p hz)

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)] in
theorem value_change (i j : ι) {x : M} (hx : x∈(c).baseSet i∩(c).baseSet j) :
    value G proj d F j x=G.mat ((c).transition i j x)*value G proj d F i x*
      MatrixFiber.transpose (G.mat ((c).transition i j x)) := by
  rw [value,value,PrincipalGaugeSmoothRealization.coefficient_eq G proj d F j hx.2,
    PrincipalGaugeSmoothRealization.coefficient_eq G proj d F i hx.1]
  exact PrincipalAtlasH1LocalTransport.coordinate_change G c i j
    (PrincipalGaugeOriginalClassification.multiplier G proj d F) hx

omit [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M=>TangentSpace I x)] in
include hF in
theorem coordinate_derivative_change (i j : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames j) p) (v : Domain) :
    fderiv ℝ (coordinate G proj d F j p) y v=
      fderiv ℝ (PrincipalFrameCoordinates.coordinate datum i j p) y v*coordinate G proj d F i p y*
        MatrixFiber.transpose (PrincipalFrameCoordinates.coordinate datum i j p y)+
      PrincipalFrameCoordinates.coordinate datum i j p y*fderiv ℝ (coordinate G proj d F i p) y v*
        MatrixFiber.transpose (PrincipalFrameCoordinates.coordinate datum i j p y)+
      PrincipalFrameCoordinates.coordinate datum i j p y*coordinate G proj d F i p y*
        MatrixFiber.transpose (fderiv ℝ (PrincipalFrameCoordinates.coordinate datum i j p) y v) := by
  have he : coordinate G proj d F j p =ᶠ[𝓝 y] fun z=>
      PrincipalFrameCoordinates.coordinate datum i j p z*coordinate G proj d F i p z*
        MatrixFiber.transpose (PrincipalFrameCoordinates.coordinate datum i j p z) :=
    Filter.Eventually.mono ((SmoothBundleFrame.source_open (frames i) (frames j) p).mem_nhds hy)
      (fun _ hz=>value_change G proj d F i j (SmoothBundleFrame.source_frames (frames i) (frames j) p hz))
  have hK := ((PrincipalFrameCoordinates.smooth datum i j p).contDiffAt
    ((SmoothBundleFrame.source_open (frames i) (frames j) p).mem_nhds hy)).differentiableAt (by norm_num)
  have hQ := ((coordinate_smooth G proj d F hF i p).contDiffAt
    ((SmoothBundleFrame.source_open (frames i) (frames i) p).mem_nhds (source_left G proj d hy))).differentiableAt (by norm_num)
  exact (congrArg (fun L : Domain→L[ℝ] MatrixFiber rank=>L v) he.fderiv_eq).trans
    (derivative_conjugate hK hQ v)

variable {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G (PrincipalBundleAtlas.cocycle G proj d) J)

/-- The actual ORIGINAL pullback total potential Q-transpose A Q +
Q-transpose dQ, as a tangent-to-matrix continuous linear map. -/
def potential (t : ℝ) (i : ι) (x : M) : TangentSpace I x→L[ℝ] MatrixFiber rank :=
  (PrincipalReferenceOneForm.conjugation (MatrixFiber.transpose (value G proj d F i x))).comp
    (s.potential t i x)+
  (ContinuousLinearMap.mul ℝ (MatrixFiber rank) (MatrixFiber.transpose (value G proj d F i x))).comp
    (ManifoldVectorDerivative.derivative (value G proj d F i) x)

omit [T2Space M] [CompactSpace M] in
theorem potential_apply (t : ℝ) (i : ι) (x : M) (v : TangentSpace I x) :
    potential G proj d F s t i x v=
      MatrixFiber.transpose (value G proj d F i x)*s.potential t i x v*value G proj d F i x+
      MatrixFiber.transpose (value G proj d F i x)*ManifoldVectorDerivative.derivative (value G proj d F i) x v := rfl

omit [T2Space M] [CompactSpace M] in
include hF in
private theorem vector_derivative_coordinate (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) (n : Fin 4) :
    ManifoldVectorDerivative.derivative (value G proj d F i) ((chartAt Domain p).symm y)
      (frame p ((chartAt Domain p).symm y) n)=fderiv ℝ (coordinate G proj d F i p) y (EuclideanSpace.single n 1) := by
  have hx := (SmoothBundleFrame.source_frames (frames i) (frames i) p hy).1
  have hd := ((hF i).contMDiffAt ((frames i).open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have he := ChartVectorDerivative.coordinate p
    ((chartAt Domain p).map_target (SmoothBundleFrame.source_target (frames i) (frames i) p hy)) hd n
  rw [(chartAt Domain p).right_inv (SmoothBundleFrame.source_target (frames i) (frames i) p hy)] at he
  exact he

omit [T2Space M] [CompactSpace M] in
include hF in
theorem potential_coordinate (t : ℝ) (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) (n : Fin 4) :
    potential G proj d F s t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)=
      MatrixFiber.transpose (coordinate G proj d F i p y)*
        s.potential t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)*
          coordinate G proj d F i p y+
      MatrixFiber.transpose (coordinate G proj d F i p y)*
        fderiv ℝ (coordinate G proj d F i p) y (EuclideanSpace.single n 1) := by
  rw [potential_apply,vector_derivative_coordinate G proj d F hF i p hy]
  rfl

omit [T2Space M] [CompactSpace M] in
include hF in
private theorem potential_coordinate_lie {t : ℝ} (ht : t∈J) (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) (n : Fin 4) :
    potential G proj d F s t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)∈G.lie := by
  rw [potential_coordinate G proj d F hF s t i p hy n]
  apply G.lie.add_mem
  · have hl := G.conjugate_mem (G.transpose_mem (coordinate_group G proj d F i p hy))
      (s.lie t ht i _ (SmoothBundleFrame.source_frames (frames i) (frames i) p hy).1 (frame p _ n))
    simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose] using hl
  · exact left_log_mem G (((coordinate_smooth G proj d F hF i p).contDiffAt
      ((SmoothBundleFrame.source_open (frames i) (frames i) p).mem_nhds hy)).differentiableAt (by norm_num))
      (coordinate_group_eventually G proj d F i p hy) (EuclideanSpace.single n 1)

omit [T2Space M] [CompactSpace M] in
include hF in
theorem potential_lie {t : ℝ} (ht : t∈J) (i : ι) {x : M} (hx : x∈(c).baseSet i) (v : TangentSpace I x) :
    potential G proj d F s t i x v∈G.lie := by
  have hc := mem_chart_source Domain x
  have hs : chartAt Domain x x∈SmoothBundleFrame.source (frames i) (frames i) x := ⟨x,⟨hc,hx,hx⟩,rfl⟩
  rw [BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) x) hc v,map_sum]
  apply G.lie.sum_mem
  intro n _
  rw [map_smul]
  apply G.lie.smul_mem
  have hl := potential_coordinate_lie G proj d F hF s ht i x hs n
  rw [(chartAt Domain x).left_inv hc] at hl
  exact hl

omit [T2Space M] [CompactSpace M] in
include hF in
private theorem potential_affine_coordinate {t : ℝ} (ht : t∈J) (i j : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames j) p) (n : Fin 4) :
    potential G proj d F s t j ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)=
      PrincipalReferenceOneForm.pureForm datum i j ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)+
      ClosedMatrixGroup.conjugate ((datum).transition i j ((chartAt Domain p).symm y))
        (potential G proj d F s t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)) := by
  let K := PrincipalFrameCoordinates.coordinate datum i j p
  have hK := ((PrincipalFrameCoordinates.smooth datum i j p).contDiffAt
    ((SmoothBundleFrame.source_open (frames i) (frames j) p).mem_nhds hy)).differentiableAt (by norm_num)
  have hKg := PrincipalFrameCoordinates.group_eventually datum i j p hy
  have hKm := (datum).group_mem i j _ (SmoothBundleFrame.source_frames (frames i) (frames j) p hy)
  have hQ := value_change G proj d F i j (SmoothBundleFrame.source_frames (frames i) (frames j) p hy)
  have hD := coordinate_derivative_change G proj d F hF i j p hy (EuclideanSpace.single n 1)
  have ha := congrArg (fun B=>B (frame p ((chartAt Domain p).symm y) n))
    (s.affine t ht i j _ (SmoothBundleFrame.source_frames (frames i) (frames j) p hy))
  change s.potential t j _ (frame p _ n)=PrincipalReferenceOneForm.pureForm datum i j _ (frame p _ n)+
    ClosedMatrixGroup.conjugate (K y) (s.potential t i _ (frame p _ n)) at ha
  rw [PrincipalReferenceOneForm.pure_coordinates datum i j p hy n] at ha ⊢
  rw [potential_coordinate G proj d F hF s t j p (source_right G proj d hy) n,
    potential_coordinate G proj d F hF s t i p (source_left G proj d hy) n,ha,hD]
  change coordinate G proj d F j p y=K y*coordinate G proj d F i p y*MatrixFiber.transpose (K y) at hQ
  rw [hQ]
  have he := pullback_covariance (K y) (MatrixFiber.transpose (K y))
    (fderiv ℝ K y (EuclideanSpace.single n 1)) (MatrixFiber.transpose (fderiv ℝ K y (EuclideanSpace.single n 1)))
    (coordinate G proj d F i p y) (MatrixFiber.transpose (coordinate G proj d F i p y))
    (fderiv ℝ (coordinate G proj d F i p) y (EuclideanSpace.single n 1))
    (s.potential t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n))
    (G.left_inverse hKm) (G.orthogonal _ hKm) (G.left_inverse (coordinate_group G proj d F i p (source_left G proj d hy)))
    (inverse_derivative G hK hKg (EuclideanSpace.single n 1))
  simpa only [K,PrincipalFrameCoordinates.potential,PrincipalFrameCoordinates.coordinate,ClosedMatrixGroup.conjugate,neg_mul,MatrixFiber.transpose_mul,
    MatrixFiber.transpose_transpose,mul_assoc] using he

omit [T2Space M] [CompactSpace M] in
include hF in
theorem potential_affine {t : ℝ} (ht : t∈J) (i j : ι) {x : M} (hx : x∈(c).baseSet i∩(c).baseSet j) :
    potential G proj d F s t j x=PrincipalReferenceOneForm.pureForm datum i j x+
      (PrincipalReferenceOneForm.conjugation ((datum).transition i j x)).comp (potential G proj d F s t i x) := by
  let B := PrincipalReferenceOneForm.pureForm datum i j x+
    (PrincipalReferenceOneForm.conjugation ((datum).transition i j x)).comp (potential G proj d F s t i x)
  have hc := mem_chart_source Domain x
  have hs : chartAt Domain x x∈SmoothBundleFrame.source (frames i) (frames j) x := ⟨x,⟨hc,hx.1,hx.2⟩,rfl⟩
  have hcoord (n : Fin 4) : potential G proj d F s t j x (frame x x n)=B (frame x x n) := by
    have he := potential_affine_coordinate G proj d F hF s ht i j x hs n
    rw [(chartAt Domain x).left_inv hc] at he
    exact he
  ext v
  change potential G proj d F s t j x v=B v
  rw [BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) x) hc v,map_sum,map_sum]
  simp only [map_smul]
  exact Finset.sum_congr rfl (fun n _=>congrArg (fun q : MatrixFiber rank=>
    ((trivializationAt Domain (TangentSpace I) x).continuousLinearMapAt ℝ x v) n • q) (hcoord n))

omit [T2Space M] [CompactSpace M] in
include hF in
theorem potential_smooth (i : ι) (p : M) (n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain=>potential G proj d F s z.1 i ((chartAt Domain p).symm z.2)
        (frame p ((chartAt Domain p).symm z.2) n))
      (J×ˢSmoothBundleFrame.source (frames i) (frames i) p) := by
  have hQ := coordinate_smooth G proj d F hF i p
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (coordinate G proj d F i p))
      (SmoothBundleFrame.source (frames i) (frames i) p) := by
    intro y hy
    exact (((hQ.contDiffAt ((SmoothBundleFrame.source_open (frames i) (frames i) p).mem_nhds hy)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt)
  have hQJ := hQ.comp (contDiffOn_snd (s := J×ˢSmoothBundleFrame.source (frames i) (frames i) p)) (fun _ hz=>hz.2)
  have hconst : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Domain=>(EuclideanSpace.single n (1 : ℝ) : Domain))
      (SmoothBundleFrame.source (frames i) (frames i) p) := contDiffOn_const
  have hDJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain=>fderiv ℝ (coordinate G proj d F i p) z.2 (EuclideanSpace.single n 1))
      (J×ˢSmoothBundleFrame.source (frames i) (frames i) p) :=
    (hD.clm_apply hconst).comp
      (contDiffOn_snd (s := J×ˢSmoothBundleFrame.source (frames i) (frames i) p)) (fun _ hz=>hz.2)
  have hQT := MatrixFiber.transposeL.contDiff.comp_contDiffOn hQJ
  apply (((hQT.mul (s.smooth i p n)).mul hQJ).add (hQT.mul hDJ)).congr
  intro z hz
  exact potential_coordinate G proj d F hF s z.1 i p hz.2 n

/-- The actual smooth principal pullback connection; all three fields
are proved from the given source and genuine smooth automorphism. -/
def data : OriginalPrincipalSmoothSourceDifference.Data G c J where
  potential := potential G proj d F s
  lie _t ht i _x hx v := potential_lie G proj d F hF s ht i hx v
  affine _t ht i j _x hx := potential_affine G proj d F hF s ht i j hx
  smooth i p n := potential_smooth G proj d F hF s i p n

include hF in
/-- The full reference-subtracted change law is derived from the proved
pullback affine law and the SAME full original reference. -/
theorem difference_change {t : ℝ} (ht : t∈J) (i j : ι) {x : M} (hx : x∈(c).baseSet i∩(c).baseSet j) :
    potential G proj d F s t j x-OriginalPrincipalReferenceOneForm.form G c j x=
      (PrincipalReferenceOneForm.conjugation ((datum).transition i j x)).comp
        (potential G proj d F s t i x-OriginalPrincipalReferenceOneForm.form G c i x) :=
  OriginalPrincipalSmoothSourceDifference.difference_change G c (data G proj d F hF s) ht i j hx

/-- ONE actual global Lie-bundle deviation of the pulled-back connection.
No canonical H1 graph or desired gluing/action identity is supplied. -/
def lieDeviation {t : ℝ} (_ht : t∈J) (x : M) :
    TangentSpace I x→L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x :=
  G.lie.orthogonalProjectionOnto.comp (OriginalPrincipalSmoothSourceDifference.field G c (data G proj d F hF s) t x)

/-- The typed Lie projection is exactly the SAME constructed ambient
field, pointwise, by the derived proper Lie membership. -/
theorem embed_lieDeviation {t : ℝ} (ht : t∈J) (x : M) (v : TangentSpace I x) :
    CocycleAdjointBundles.embed G c x (lieDeviation G proj d F hF s ht x v)=
      OriginalPrincipalSmoothSourceDifference.field G c (data G proj d F hF s) t x v := by
  change G.lie.starProjection (OriginalPrincipalSmoothSourceDifference.field G c (data G proj d F hF s) t x v)=_
  exact G.lie.starProjection_eq_self_iff.mpr ((CocycleLieFiberRange.mem_fiber_iff G c x _).mp
    (OriginalPrincipalSmoothSourceDifference.field_lie G c (data G proj d F hF s) ht x v))

/-- Every valid ORIGINAL frame recovers the literal pullback minus the
SAME full original reference from this ONE global typed Lie one-form. -/
theorem original_coordinates {t : ℝ} (ht : t∈J) (i : ι) {x : M} (hx : x∈(c).baseSet i) (v : TangentSpace I x) :
    (frames i).continuousLinearMapAt ℝ x
        (CocycleAdjointBundles.embed G c x (lieDeviation G proj d F hF s ht x v))=
      potential G proj d F s t i x v-OriginalPrincipalReferenceOneForm.form G c i x v := by
  rw [embed_lieDeviation G proj d F hF s ht]
  exact OriginalPrincipalSmoothSourceDifference.field_coordinate G c (data G proj d F hF s) ht i hx v

omit [T2Space M] [CompactSpace M] in
include hF in
/-- The literal inverse TOTAL equation for this actual pullback is a
conclusion of proper orthogonality and its full differentiated formula. -/
theorem inverse_total_coordinate (t : ℝ) (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) (n : Fin 4) :
    s.potential t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)=
      coordinate G proj d F i p y*
        potential G proj d F s t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)*
          MatrixFiber.transpose (coordinate G proj d F i p y)-
      fderiv ℝ (coordinate G proj d F i p) y (EuclideanSpace.single n 1)*
        MatrixFiber.transpose (coordinate G proj d F i p y) := by
  rw [potential_coordinate G proj d F hF s t i p hy n]
  exact (undo_pullback (coordinate G proj d F i p y) (MatrixFiber.transpose (coordinate G proj d F i p y))
    (fderiv ℝ (coordinate G proj d F i p) y (EuclideanSpace.single n 1))
    (s.potential t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n))
    (G.orthogonal _ (coordinate_group G proj d F i p hy))).symm

end
end YangMillsUniqueness.Geometry.OriginalSmoothPrincipalPullback
