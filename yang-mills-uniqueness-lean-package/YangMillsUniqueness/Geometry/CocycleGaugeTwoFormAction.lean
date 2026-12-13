import YangMillsUniqueness.Geometry.CocycleGaugeL2Multiplication
import YangMillsUniqueness.Geometry.CocycleIntrinsicTwoFormL2Space
import YangMillsUniqueness.Geometry.BundleAtlasL2TensorReconstruction
import YangMillsUniqueness.Geometry.CocycleOriginalFrameMetric

/-! The same genuine global proper H1 gauge acts on actual intrinsic
adjoint two-forms. All coordinate compatibility is derived from the
associated bundle, rather than supplied as an action contract. -/
namespace YangMillsUniqueness.Geometry.CocycleGaugeTwoFormAction
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

private theorem matrix_covariance {rank : ℕ} (K S X : MatrixFiber rank)
    (hK : MatrixFiber.transpose K*K=1) :
    K*(MatrixFiber.transpose S*X*S)*MatrixFiber.transpose K=
      MatrixFiber.transpose (K*S*MatrixFiber.transpose K)*(K*X*MatrixFiber.transpose K)*
        (K*S*MatrixFiber.transpose K) := by
  have hc (Z : MatrixFiber rank) : MatrixFiber.transpose K*(K*Z)=Z := by
    rw [←mul_assoc,hK,one_mul]
  have ht : MatrixFiber.transpose (K*S*MatrixFiber.transpose K)=
      K*MatrixFiber.transpose S*MatrixFiber.transpose K := by
    rw [MatrixFiber.transpose_mul,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]
    simp only [mul_assoc]
  rw [ht]
  simp only [mul_assoc,hc]

private theorem matrix_inverse_cancel {rank : ℕ} (S X : MatrixFiber rank)
    (hS : S*MatrixFiber.transpose S=1) :
    S*(MatrixFiber.transpose S*X*S)*MatrixFiber.transpose S=X := by
  calc
    _ = (S*MatrixFiber.transpose S)*X*(S*MatrixFiber.transpose S) := by simp only [mul_assoc]
    _ = _ := by rw [hS,one_mul,mul_one]

variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "Ambient" => CocycleCanonicalFrames.Ambient G c
local notation "Index" => CocycleWeakFlowSetting.Index G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := Ambient)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := Ambient)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := Ambient)
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c
local notation "Space" => CocycleIntrinsicTwoFormL2Space.Space G c
local notation "localValue" => CocycleIntrinsicTwoFormL2Space.localValue G c
local instance intrinsicNormedAddCommGroup : NormedAddCommGroup Space := inferInstance
local instance intrinsicNormedSpace : NormedSpace ℝ Space := inferInstance
local instance rawNormedAddCommGroup : NormedAddCommGroup (CocycleIntrinsicTwoFormL2Space.Raw G c) :=
  (PrincipalLieL2TwoFormAtlas.space (rank := rank) (M := M) (E := Ambient) G).normedAddCommGroup
local instance rawNormedSpace : NormedSpace ℝ (CocycleIntrinsicTwoFormL2Space.Raw G c) where
  norm_smul_le a F := by
    change ‖a•F.val.val.val‖≤‖a‖*‖F.val.val.val‖
    exact norm_smul_le _ _
def rawValue (F : Space) : CocycleIntrinsicTwoFormL2Space.Raw G c :=
  (CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F

def native (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  FixedOrthogonalConjugation.tensorL (localGauge R i).value.val
    ((localGauge R i).value.property.mono fun _ hx=>G.orthogonal _ hx) (localValue i F)

omit [T2Space M] in
theorem native_ae (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    native G c R F i=ᵐ[domainMeasure (patches i).U]
      fun y=>TensorCurvatureTransfer.action ((localGauge R i).value.val y) (localValue i F y) :=
  TensorCurvatureTransfer.conjugate_ae (localGauge R i).value.val (localValue i F)
    ((localGauge R i).value.property.mono fun _ hx=>G.orthogonal _ hx)

def fiberAction (R : CocycleProperH1Gauge.Space G c) (x : M) : Ambient x→L[ℝ]Ambient x :=
  GroupAdjointOperator.ambient (MatrixFiber.transpose (CocycleProperH1Gauge.representative G c R x))

def field (R : CocycleProperH1Gauge.Space G c) (F : Space) (x : M) :
    TangentSpace I x→L[ℝ]TangentSpace I x→L[ℝ]Ambient x :=
  ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (Ambient x) (Ambient x)) (fiberAction G c R x)).comp
    (PrincipalLieL2TwoFormAtlas.representative (rank := rank) (M := M) (E := Ambient) G (rawValue G c F) x)

omit [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
theorem fiber_coordinates (R : CocycleProperH1Gauge.Space G c) (i : ι) {x : M}
    (hx : x∈c.baseSet i) (X : Ambient x) :
    ((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x
      (fiberAction G c R x X)=
    MatrixFiber.transpose (((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x
      (CocycleProperH1Gauge.representative G c R x))*
      (((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x X)*
      (((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x
        (CocycleProperH1Gauge.representative G c R x)) := by
  rw [(CocycleAdjointBundles.ambientCore G c).localTriv_continuousLinearMapAt hx]
  exact matrix_covariance _ _ _ (G.left_inverse (G.mat_mem (c.transition (c.indexAt x) i x)))

omit [T2Space M] in
theorem field_coefficients (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    ∀ᵐ y∂domainMeasure (patches i).U,∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (field G c R F) y a b=
        native G c R F i y a b := by
  filter_upwards [PrincipalLieL2TwoFormAtlas.representative_coefficients (rank := rank) (M := M) (E := Ambient) G (rawValue G c F) i,
    CocycleProperH1Gauge.localGauge_value_ae G c R i,native_ae G c R F i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hF hR hn hy
  intro a b
  have hframe := fiber_coordinates G c R (CocycleCanonicalFrames.frameIndex G c i)
    (CompactBundleCover.frame_domain i hy)
    (PrincipalLieL2TwoFormAtlas.representative (rank := rank) (M := M) (E := Ambient) G (rawValue G c F) ((chartAt Domain (centers i)).symm y)
      (frame (centers i) _ a) (frame (centers i) _ b))
  change BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (field G c R F) y a b=
    MatrixFiber.transpose (CocycleProperH1Gauge.coordinates G c R i y)*
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
        (PrincipalLieL2TwoFormAtlas.representative (rank := rank) (M := M) (E := Ambient) G (rawValue G c F)) y a b*
      CocycleProperH1Gauge.coordinates G c R i y at hframe
  rw [hframe,hF a b,←hR,hn]
  rfl

def atlas (R : CocycleProperH1Gauge.Space G c) (F : Space) :
    BundleAtlasL2TensorSpace.Space centers patches frames :=
  BundleAtlasL2TensorReconstruction.assemble centers patches frames CompactBundleCover.frame_domain
    (field G c R F) (native G c R F) (field_coefficients G c R F)

omit [T2Space M] in
theorem atlas_localValue (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    BundleAtlasL2TensorSpace.localValue centers patches frames i (atlas G c R F)=native G c R F i := rfl

omit [T2Space M] in
theorem native_skew (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    ∀ᵐ y∂domainMeasure (patches i).U,∀ a b : Fin 4,
      native G c R F i y a b= -native G c R F i y b a := by
  filter_upwards [native_ae G c R F i,
    BundleAtlasL2TensorSpace.skew_ae centers patches frames (rawValue G c F).val i] with y hn hs
  intro a b
  rw [hn]
  simp only [TensorCurvatureTransfer.action_apply]
  change MatrixFiber.transpose ((localGauge R i).value.val y)*(localValue i F y a b)*(localGauge R i).value.val y=_
  change ∀ a b : Fin 4,localValue i F y a b= -localValue i F y b a at hs
  rw [hs a b]
  simp only [mul_neg,neg_mul]

omit [T2Space M] in
theorem atlas_mem_skew (R : CocycleProperH1Gauge.Space G c) (F : Space) :
    atlas G c R F∈BundleAtlasL2TensorSpace.skew centers patches frames := by
  apply (BundleAtlasL2TensorSpace.mem_skew_iff centers patches frames _).mpr
  intro i a b
  apply Lp.ext
  filter_upwards [BundleAtlasL2TensorSpace.entry_ae centers patches frames i a b (atlas G c R F),
    BundleAtlasL2TensorSpace.entry_ae centers patches frames i b a (atlas G c R F),
    Lp.coeFn_neg (BundleAtlasL2TensorSpace.entry centers patches frames i b a (atlas G c R F)),
    native_skew G c R F i] with y hab hba hneg hs
  change (-BundleAtlasL2TensorSpace.entry centers patches frames i b a (atlas G c R F)) y=
    -(BundleAtlasL2TensorSpace.entry centers patches frames i b a (atlas G c R F) y) at hneg
  rw [hneg,hab,hba]
  exact hs a b

def twoFormAtlas (R : CocycleProperH1Gauge.Space G c) (F : Space) :
    BundleAtlasL2TensorSpace.TwoFormSpace centers patches frames :=
  ⟨atlas G c R F,atlas_mem_skew G c R F⟩

omit [T2Space M] in
theorem native_lie (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    ∀ᵐ y∂domainMeasure (patches i).U,∀ a b : Fin 4,native G c R F i y a b∈G.lie := by
  filter_upwards [native_ae G c R F i,CocycleIntrinsicTwoFormL2Space.localValue_ae_lie G c F i,
    (localGauge R i).value.property] with y hn hF hR
  intro a b
  rw [hn]
  exact G.conjugate_mem (G.transpose_mem hR) (hF a b)

def rawAction (R : CocycleProperH1Gauge.Space G c) (F : Space) :
    CocycleIntrinsicTwoFormL2Space.Raw G c := by
  refine ⟨twoFormAtlas G c R F,?_⟩
  exact (PrincipalLieL2TwoFormAtlas.mem_iff (rank := rank) (M := M) (E := Ambient) G _).mpr (native_lie G c R F)

def action (R : CocycleProperH1Gauge.Space G c) (F : Space) : Space :=
  CocycleIntrinsicTwoFormL2Space.equivalence G c (rawAction G c R F)

omit [T2Space M] in
theorem action_localValue (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    localValue i (action G c R F)=native G c R F i := rfl

omit [T2Space M] in
theorem ext {F H : Space} (h : ∀ i : Index,localValue i F=localValue i H) : F=H := by
  apply (CocycleIntrinsicTwoFormL2Space.equivalence G c).symm.injective
  apply Subtype.ext
  apply Subtype.ext
  exact BundleAtlasL2TensorSpace.ext centers patches frames h

omit [T2Space M] in
theorem action_add (R : CocycleProperH1Gauge.Space G c) (F H : Space) :
    action G c R (F+H)=action G c R F+action G c R H := by
  apply ext G c
  intro i
  simp only [action_localValue,map_add,native]

omit [T2Space M] in
theorem action_smul (R : CocycleProperH1Gauge.Space G c) (a : ℝ) (F : Space) :
    action G c R (a•F)=a•action G c R F := by
  apply ext G c
  intro i
  simp only [action_localValue,map_smul,native]

omit [T2Space M] in
theorem norm_rawAction (R : CocycleProperH1Gauge.Space G c) (F : Space) :
    ‖rawAction G c R F‖=‖rawValue G c F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ∑ i : Index,‖native G c R F i‖^2 :=
      BundleAtlasL2TensorSpace.norm_sq centers patches frames (atlas G c R F)
    _ = ∑ i : Index,‖localValue i F‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : ℝ=>z^2) (TensorCurvatureTransfer.norm_conjugate
        (localGauge R i).value.val (localValue i F)
        ((localGauge R i).value.property.mono fun _ hx=>G.orthogonal _ hx))
    _ = _ := (BundleAtlasL2TensorSpace.norm_sq centers patches frames (rawValue G c F).val.val).symm

omit [T2Space M] in
theorem norm_action_le (R : CocycleProperH1Gauge.Space G c) (F : Space) :
    ‖action G c R F‖≤(Real.sqrt (CocycleIntrinsicTwoFormL2Space.data G c).upper*
      (Real.sqrt (CocycleIntrinsicTwoFormL2Space.data G c).lower)⁻¹)*‖F‖ := by
  calc
    _ ≤ Real.sqrt (CocycleIntrinsicTwoFormL2Space.data G c).upper*‖rawAction G c R F‖ :=
      CoerciveHilbertRenorming.norm_to_le _ _
    _ = Real.sqrt (CocycleIntrinsicTwoFormL2Space.data G c).upper*‖rawValue G c F‖ := by rw [norm_rawAction]
    _ ≤ Real.sqrt (CocycleIntrinsicTwoFormL2Space.data G c).upper*
        ((Real.sqrt (CocycleIntrinsicTwoFormL2Space.data G c).lower)⁻¹*‖F‖) :=
      mul_le_mul_of_nonneg_left (CoerciveHilbertRenorming.norm_from_le _ _) (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

def actionL (R : CocycleProperH1Gauge.Space G c) : Space→L[ℝ]Space :=
  LinearMap.mkContinuous
    { toFun := action G c R
      map_add' := action_add G c R
      map_smul' := action_smul G c R }
    _ (norm_action_le G c R)

omit [T2Space M] in
theorem actionL_localValue (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    localValue i (actionL G c R F)=FixedOrthogonalConjugation.tensorL (localGauge R i).value.val
      ((localGauge R i).value.property.mono fun _ hx=>G.orthogonal _ hx) (localValue i F) := rfl

omit [T2Space M] in
theorem continuous_action (R : CocycleProperH1Gauge.Space G c) : Continuous (action G c R) :=
  (actionL G c R).continuous

omit [T2Space M] in
theorem continuousOn_action (R : CocycleProperH1Gauge.Space G c) {J : Set ℝ} {F : ℝ→Space}
    (hF : ContinuousOn F J) : ContinuousOn (fun t=>actionL G c R (F t)) J :=
  (actionL G c R).continuous.comp_continuousOn hF

omit [T2Space M] in
theorem inverse_native_action (R : CocycleProperH1Gauge.Space G c) (F : Space) (i : Index) :
    MetricRoughGaugeLocalEquation.localCurvature G c i (localGauge R i).value.val
      (localGauge R i).value.property (actionL G c R F)=localValue i F := by
  let Q := localGauge R i
  let hQ := Q.value.property.mono fun _ hx=>G.orthogonal _ hx
  change FixedOrthogonalConjugationInverse.tensor Q.value.val hQ (native G c R F i)=localValue i F
  apply Lp.ext
  filter_upwards [TensorCurvatureTransfer.conjugate_ae
      (FixedOrthogonalConjugationInverse.inverseValue Q.value.val) (native G c R F i)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal Q.value.val hQ),
    FixedOrthogonalConjugationInverse.inverseValue_ae Q.value.val,native_ae G c R F i,hQ]
      with y ho hi hn horth
  change FixedOrthogonalConjugationInverse.tensor Q.value.val hQ (native G c R F i) y=_ at ho
  change native G c R F i y=TensorCurvatureTransfer.action (Q.value.val y) (localValue i F y) at hn
  rw [ho,hi,hn]
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro b
  simp only [TensorCurvatureTransfer.action_apply,MatrixFiber.transpose_transpose]
  exact matrix_inverse_cancel _ _ horth

omit [T2Space M] in
theorem eq_action_of_localCurvature (R : CocycleProperH1Gauge.Space G c) (F H : Space)
    (h : ∀ i : Index,MetricRoughGaugeLocalEquation.localCurvature G c i
      (localGauge R i).value.val (localGauge R i).value.property F=localValue i H) :
    F=actionL G c R H := by
  apply ext G c
  intro i
  let Q := localGauge R i
  let hQ := Q.value.property.mono fun _ hx=>G.orthogonal _ hx
  have hi : FixedOrthogonalConjugationInverse.tensor Q.value.val hQ (localValue i F)=localValue i H := h i
  have hc := FixedOrthogonalConjugationInverse.tensor_cancel Q.value.val hQ (localValue i F)
  rw [hi] at hc
  exact hc.symm

omit [T2Space M] in
theorem continuousOn_of_localCurvature (R : CocycleProperH1Gauge.Space G c)
    {J : Set ℝ} {F H : ℝ→Space} (hH : ContinuousOn H J)
    (h : ∀ t∈J,∀ i : Index,MetricRoughGaugeLocalEquation.localCurvature G c i
      (localGauge R i).value.val (localGauge R i).value.property (F t)=localValue i (H t)) :
    ContinuousOn F J := by
  apply (continuousOn_action G c R hH).congr
  intro t ht
  exact eq_action_of_localCurvature G c R (F t) (H t) (h t ht)

end
end YangMillsUniqueness.Geometry.CocycleGaugeTwoFormAction
