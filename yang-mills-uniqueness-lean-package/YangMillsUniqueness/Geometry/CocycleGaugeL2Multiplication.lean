import YangMillsUniqueness.Geometry.CocycleProperH1Gauge
import YangMillsUniqueness.Geometry.CompactBundleL2Space

/-! Actual global proper-zero-form actions on L2 bundle one-forms.
All native chart/frame constraints follow from the SAME global gauge
and the actual L2 atlas; no action-compatibility premise is supplied. -/
namespace YangMillsUniqueness.Geometry.CocycleGaugeL2Multiplication
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

/-- False is Ad(S); true is right multiplication by S-transpose. -/
def raw (k : Bool) (S A : MatrixFiber rank) : MatrixFiber rank :=
  if k then A*MatrixFiber.transpose S else S*A*MatrixFiber.transpose S

def array (k : Bool) (S : MatrixFiber rank) (A : CoefficientFiber rank) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun a => raw k S (A a))

theorem array_sub (k : Bool) (S : MatrixFiber rank) (A B : CoefficientFiber rank) :
    array k S (A-B)=array k S A-array k S B := by
  apply PiLp.ext
  intro n
  cases k <;> simp only [array,raw,Bool.false_eq_true,ite_false,ite_true,PiLp.toLp_apply,PiLp.sub_apply,mul_sub,sub_mul]

theorem action_array (k : Bool) (L : Domain →L[ℝ] Domain) (S : MatrixFiber rank) (A : CoefficientFiber rank) :
    NonlinearChartDifferential.action L (array k S A)=array k S (NonlinearChartDifferential.action L A) := by
  apply PiLp.ext
  intro a
  cases k <;> simp only [NonlinearChartDifferential.action_apply,array,raw,Bool.false_eq_true,ite_false,ite_true,PiLp.toLp_apply]
  · simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  · simp only [Finset.sum_mul,smul_mul_assoc]

theorem raw_covariance (k : Bool) (K Ki S A : MatrixFiber rank) (hK : Ki=MatrixFiber.transpose K)
    (hInv : Ki*K=1) : raw k (K*S*Ki) (K*A*Ki)=K*raw k S A*Ki := by
  have hc (X : MatrixFiber rank) : Ki*(K*X)=X := by rw [←mul_assoc,hInv,one_mul]
  have ht : MatrixFiber.transpose (K*S*Ki)=K*MatrixFiber.transpose S*Ki := by
    rw [MatrixFiber.transpose_mul,MatrixFiber.transpose_mul,hK,MatrixFiber.transpose_transpose]
    simp only [mul_assoc]
  cases k <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true] <;> rw [ht] <;> simp only [mul_assoc,hc]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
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
local notation "datum" => CocycleCanonicalFrames.frameData G c
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c
abbrev OneForm := CompactBundleL2Space.Space (rank := rank) (E := AmbientFiber)
local notation "coefficient" => CompactBundleL2Space.localValue (rank := rank) (E := AmbientFiber)

def native (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) (i : J) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) :=
  let Q := localGauge S i
  let hQ := Q.value.property.mono fun _ hx => G.orthogonal _ hx
  if k then OrthogonalLpAction.right
    (Lp.aestronglyMeasurable (FixedOrthogonalConjugationInverse.inverseValue Q.value.val))
    (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ) (coefficient i a)
  else FixedOrthogonalConjugationInverse.coefficient Q.value.val hQ (coefficient i a)

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem native_ae (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) (i : J) :
    native G c k S a i =ᵐ[domainMeasure (patches i).U]
      fun x => array k ((localGauge S i).value.val x) (coefficient i a x) := by
  let Q := localGauge S i
  let hQ := Q.value.property.mono fun _ hx => G.orthogonal _ hx
  cases k with
  | false =>
    filter_upwards [FixedOrthogonalConjugation.coefficient_ae (FixedOrthogonalConjugationInverse.inverseValue Q.value.val)
        (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ) (coefficient i a),
      FixedOrthogonalConjugationInverse.inverseValue_ae Q.value.val] with x ha ht
    change native G c false S a i x=_ at ha
    rw [ha]
    apply PiLp.ext
    intro n
    change MatrixFiber.transpose (FixedOrthogonalConjugationInverse.inverseValue Q.value.val x)*coefficient i a x n*
      FixedOrthogonalConjugationInverse.inverseValue Q.value.val x=Q.value.val x*coefficient i a x n*MatrixFiber.transpose (Q.value.val x)
    rw [ht,MatrixFiber.transpose_transpose]
  | true =>
    filter_upwards [OrthogonalLpAction.right_ae
        (Lp.aestronglyMeasurable (FixedOrthogonalConjugationInverse.inverseValue Q.value.val))
        (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ) (coefficient i a),
      FixedOrthogonalConjugationInverse.inverseValue_ae Q.value.val] with x ha ht
    apply PiLp.ext
    intro n
    exact (ha n).trans (by rw [ht];rfl)

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem norm_native (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) (i : J) :
    ‖native G c k S a i‖=‖coefficient i a‖ := by
  let Q := localGauge S i
  let hQ := Q.value.property.mono fun _ hx => G.orthogonal _ hx
  cases k
  · exact FixedOrthogonalConjugation.norm_coefficient (FixedOrthogonalConjugationInverse.inverseValue Q.value.val)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ) (coefficient i a)
  · exact OrthogonalLpAction.norm_right (Lp.aestronglyMeasurable (FixedOrthogonalConjugationInverse.inverseValue Q.value.val))
      (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ) (coefficient i a)

section Overlap
variable {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)

def left (a : OneForm G c) : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (coefficient i a)
def right (a : OneForm G c) : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (coefficient j a)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem parent_transition_ae (a : OneForm G c) : ∀ᵐ x ∂domainMeasure o.U,∀ n : Fin 4,
    left G c o a x n=GeometricPhysicalConnectionOverlap.transition G c o x*right G c o a x n*
      MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x) := by
  letI := o.frame_mem
  have he := BundleAtlasL2Space.overlap centers patches frames a ⟨i,j,o⟩
  change BundleAtlasL2Space.leftMap centers patches frames ⟨i,j,o⟩ (coefficient i a)=
    BundleAtlasL2Space.rightMap centers patches frames ⟨i,j,o⟩ (coefficient j a) at he
  filter_upwards [BundleFrameLpTransport.transport_ae (frames i) o.frame o.leftWindow
      (chartAt Domain o.center).symm o.left_base o.left_frame_domain (Measure.restrict_mono o.left_image le_rfl) (coefficient i a),
    BundleFrameLpTransport.transport_ae (frames j) o.frame o.rightWindow
      (chartAt Domain o.center).symm o.right_base o.right_frame_domain (Measure.restrict_mono o.right_image le_rfl) (coefficient j a),
    NonlinearChartDifferential.pullL_ae o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (coefficient i a),
    NonlinearChartDifferential.pullL_ae o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (coefficient j a),
    ae_restrict_mem o.open_patch.measurableSet] with x hl hr hpl hpr hx
  change left G c o a x=_ at hpl
  change right G c o a x=_ at hpr
  intro n
  have hfi := (o.left_frame_domain (o.compact_left (o.patch_compact hx))).1
  have hfj := (o.right_frame_domain (o.compact_right (o.patch_compact hx))).1
  have hff := (o.left_frame_domain (o.compact_left (o.patch_compact hx))).2
  have hl' : (frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x) (left G c o a x n)=
      BundleAtlasL2Space.leftMap centers patches frames ⟨i,j,o⟩ (coefficient i a) x n := by
    change _=BundleFrameLpTransport.transport (frames i) o.frame o.leftWindow (chartAt Domain o.center).symm
      o.left_base o.left_frame_domain (Measure.restrict_mono o.left_image le_rfl) (coefficient i a) x n
    rw [hl,←hpl]
    rfl
  have hr' : (frames j).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x) (right G c o a x n)=
      BundleAtlasL2Space.rightMap centers patches frames ⟨i,j,o⟩ (coefficient j a) x n := by
    change _=BundleFrameLpTransport.transport (frames j) o.frame o.rightWindow (chartAt Domain o.center).symm
      o.right_base o.right_frame_domain (Measure.restrict_mono o.right_image le_rfl) (coefficient j a) x n
    rw [hr,←hpr]
    rfl
  have hp : left G c o a x n=(frames j).coordChangeL ℝ (frames i) ((chartAt Domain o.center).symm x) (right G c o a x n) := by
    apply ((frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x)).injective
    rw [hl',congrArg (fun V : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) => V x n) he,←hr']
    exact BundleFrameCocycle.coordinate (frames j) (frames i) o.frame hfj hfi hff _
  exact hp.trans ((datum).action j i _ ⟨hfj,hfi⟩ _)

def leftNative (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (native G c k S a i)
def rightNative (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (native G c k S a j)

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem leftNative_ae (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) :
    leftNative G c o k S a =ᵐ[domainMeasure o.U]
      fun x => array k ((localGauge S i).value.val (o.leftChart x)) (left G c o a x) := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.leftWindow (Measure.restrict_mono o.left_image le_rfl)
      2 (by norm_num) (native G c k S a i),
    (NonlinearChartRestriction.quasiFrom o.leftWindow (Measure.restrict_mono o.left_image le_rfl)).ae (native_ae G c k S a i),
    NonlinearChartDifferential.pullL_ae o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (coefficient i a),
    ae_restrict_mem o.open_patch.measurableSet] with x hn hs ha hx
  change leftNative G c o k S a x=NonlinearChartDifferential.action (fderiv ℝ o.leftChart x)
    (native G c k S a i (NonlinearChartMeasure.point o.leftChart x)) at hn
  change native G c k S a i (NonlinearChartMeasure.point o.leftChart x)=
    array k ((localGauge S i).value.val (NonlinearChartMeasure.point o.leftChart x))
      (coefficient i a (NonlinearChartMeasure.point o.leftChart x)) at hs
  change left G c o a x=NonlinearChartDifferential.action (fderiv ℝ o.leftChart x) (coefficient i a (NonlinearChartMeasure.point o.leftChart x)) at ha
  rw [hn,hs,action_array,←ha,NonlinearChartMeasure.point_eq o.leftChart (o.leftWindow.patch_source hx)]

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem rightNative_ae (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) :
    rightNative G c o k S a =ᵐ[domainMeasure o.U]
      fun x => array k ((localGauge S j).value.val (o.rightChart x)) (right G c o a x) := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.rightWindow (Measure.restrict_mono o.right_image le_rfl)
      2 (by norm_num) (native G c k S a j),
    (NonlinearChartRestriction.quasiFrom o.rightWindow (Measure.restrict_mono o.right_image le_rfl)).ae (native_ae G c k S a j),
    NonlinearChartDifferential.pullL_ae o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (coefficient j a),
    ae_restrict_mem o.open_patch.measurableSet] with x hn hs ha hx
  change rightNative G c o k S a x=NonlinearChartDifferential.action (fderiv ℝ o.rightChart x)
    (native G c k S a j (NonlinearChartMeasure.point o.rightChart x)) at hn
  change native G c k S a j (NonlinearChartMeasure.point o.rightChart x)=
    array k ((localGauge S j).value.val (NonlinearChartMeasure.point o.rightChart x))
      (coefficient j a (NonlinearChartMeasure.point o.rightChart x)) at hs
  change right G c o a x=NonlinearChartDifferential.action (fderiv ℝ o.rightChart x) (coefficient j a (NonlinearChartMeasure.point o.rightChart x)) at ha
  rw [hn,hs,action_array,←ha,NonlinearChartMeasure.point_eq o.rightChart (o.rightWindow.patch_source hx)]

theorem native_covariance (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) : ∀ᵐ x ∂domainMeasure o.U,∀ n : Fin 4,
    leftNative G c o k S a x n=GeometricPhysicalConnectionOverlap.transition G c o x*rightNative G c o k S a x n*
      MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x) := by
  filter_upwards [leftNative_ae G c o k S a,rightNative_ae G c o k S a,
    CocycleProperH1Gauge.localGauge_overlap_ae G c o S,parent_transition_ae G c o a,
    ae_restrict_mem o.open_patch.measurableSet] with x hl hr hs ha hx
  intro n
  rw [hl,hr]
  change raw k ((localGauge S i).value.val (o.leftChart x)) (left G c o a x n)=_
  rw [hs,ha n]
  exact raw_covariance k _ _ _ _ rfl (G.left_inverse (GeometricPhysicalConnectionOverlap.transition_group G c o hx))

theorem overlap_eq (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) :
    BundleAtlasL2Space.leftMap centers patches frames ⟨i,j,o⟩ (native G c k S a i)=
      BundleAtlasL2Space.rightMap centers patches frames ⟨i,j,o⟩ (native G c k S a j) := by
  letI := o.frame_mem
  apply Lp.ext
  filter_upwards [BundleFrameLpTransport.transport_ae (frames i) o.frame o.leftWindow
      (chartAt Domain o.center).symm o.left_base o.left_frame_domain (Measure.restrict_mono o.left_image le_rfl) (native G c k S a i),
    BundleFrameLpTransport.transport_ae (frames j) o.frame o.rightWindow
      (chartAt Domain o.center).symm o.right_base o.right_frame_domain (Measure.restrict_mono o.right_image le_rfl) (native G c k S a j),
    NonlinearChartDifferential.pullL_ae o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (native G c k S a i),
    NonlinearChartDifferential.pullL_ae o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (native G c k S a j),
    native_covariance G c o k S a,ae_restrict_mem o.open_patch.measurableSet] with x hl hr hpl hpr hn hx
  change leftNative G c o k S a x=_ at hpl
  change rightNative G c o k S a x=_ at hpr
  apply PiLp.ext
  intro n
  have hfi := (o.left_frame_domain (o.compact_left (o.patch_compact hx))).1
  have hfj := (o.right_frame_domain (o.compact_right (o.patch_compact hx))).1
  have hff := (o.left_frame_domain (o.compact_left (o.patch_compact hx))).2
  have hL : BundleAtlasL2Space.leftMap centers patches frames ⟨i,j,o⟩ (native G c k S a i) x n=
      (frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x) (leftNative G c o k S a x n) := by
    change BundleFrameLpTransport.transport (frames i) o.frame o.leftWindow (chartAt Domain o.center).symm
      o.left_base o.left_frame_domain (Measure.restrict_mono o.left_image le_rfl) (native G c k S a i) x n=_
    rw [hl,←hpl]
    rfl
  have hR : BundleAtlasL2Space.rightMap centers patches frames ⟨i,j,o⟩ (native G c k S a j) x n=
      (frames j).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x) (rightNative G c o k S a x n) := by
    change BundleFrameLpTransport.transport (frames j) o.frame o.rightWindow (chartAt Domain o.center).symm
      o.right_base o.right_frame_domain (Measure.restrict_mono o.right_image le_rfl) (native G c k S a j) x n=_
    rw [hr,←hpr]
    rfl
  have hp := (datum).action j i ((chartAt Domain o.center).symm x) ⟨hfj,hfi⟩ (rightNative G c o k S a x n)
  have hc : leftNative G c o k S a x n=(frames j).coordChangeL ℝ (frames i) ((chartAt Domain o.center).symm x)
      (rightNative G c o k S a x n) := (hn n).trans hp.symm
  calc
    _ = _ := hL
    _ = (frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x)
        ((frames j).coordChangeL ℝ (frames i) ((chartAt Domain o.center).symm x) (rightNative G c o k S a x n)) :=
      congrArg ((frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x)) hc
    _ = (frames j).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x) (rightNative G c o k S a x n) :=
      (BundleFrameCocycle.coordinate (frames j) (frames i) o.frame hfj hfi hff (rightNative G c o k S a x n)).symm
    _ = _ := hR.symm

end Overlap

/-- Actual global Ad(S) or right-inverse action; all local constraints
were proved from the same global gauge and global input one-form. -/
def transform (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) : OneForm G c := by
  refine ⟨WithLp.toLp 2 (fun i : J => native G c k S a i),?_⟩
  apply (CompatibleHilbertAtlas.mem_compatible_iff _ _ _ _ _ _ _).mpr
  rintro ⟨i,j,o⟩
  exact overlap_eq G c o k S a

theorem transform_localValue (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) (i : J) :
    coefficient i (transform G c k S a)=native G c k S a i := rfl

theorem norm_transform (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) :
    ‖transform G c k S a‖=‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ∑ i : J,‖native G c k S a i‖^2 := BundleAtlasL2Space.norm_sq centers patches frames (transform G c k S a)
    _ = ∑ i : J,‖coefficient i a‖^2 := Finset.sum_congr rfl (fun i _ => congrArg (fun r : ℝ => r^2) (norm_native G c k S a i))
    _ = _ := (BundleAtlasL2Space.norm_sq centers patches frames a).symm

theorem transform_sub (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a b : OneForm G c) :
    transform G c k S (a-b)=transform G c k S a-transform G c k S b := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  change native G c k S (a-b) i=native G c k S a i-native G c k S b i
  apply Lp.ext
  filter_upwards [native_ae G c k S (a-b) i,native_ae G c k S a i,native_ae G c k S b i,
    Lp.coeFn_sub (native G c k S a i) (native G c k S b i),Lp.coeFn_sub (coefficient i a) (coefficient i b)] with x hn ha hb hs hsub
  have hvalue : coefficient i (a-b)=coefficient i a-coefficient i b := map_sub (coefficient i) a b
  rw [hvalue] at hn
  change (native G c k S a i-native G c k S b i) x=native G c k S a i x-native G c k S b i x at hs
  change (coefficient i a-coefficient i b) x=coefficient i a x-coefficient i b x at hsub
  rw [hn,hs,ha,hb,hsub]
  exact array_sub k _ _ _

theorem isometry_transform (k : Bool) (S : CocycleProperH1Gauge.Space G c) : Isometry (transform G c k S) := by
  apply isometry_iff_dist_eq.mpr
  intro a b
  rw [dist_eq_norm,dist_eq_norm,←transform_sub,norm_transform]

theorem continuous_transform (k : Bool) (S : CocycleProperH1Gauge.Space G c) : Continuous (transform G c k S) :=
  (isometry_transform G c k S).continuous

theorem form_coefficients (k : Bool) (S : CocycleProperH1Gauge.Space G c) (a : OneForm G c) (i : J) :
    ∀ᵐ y ∂domainMeasure (patches i).U,∀ n : Fin 4,
      BundleOneFormCoordinates.coefficients (frames i) (centers i)
        (CompactBundleL2Space.representative (rank := rank) (E := AmbientFiber) (transform G c k S a)) y n=
          raw k ((localGauge S i).value.val y) (coefficient i a y n) := by
  filter_upwards [CompactBundleL2Space.representative_coefficients (rank := rank) (E := AmbientFiber) (transform G c k S a) i,
    native_ae G c k S a i] with y hc hn
  intro n
  exact (hc n).trans (congrArg (fun A : CoefficientFiber rank => A n) hn)

end
end YangMillsUniqueness.Geometry.CocycleGaugeL2Multiplication
