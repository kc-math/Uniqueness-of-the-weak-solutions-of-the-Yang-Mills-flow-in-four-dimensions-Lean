import YangMillsUniqueness.Geometry.CocycleProperH1Gauge
import YangMillsUniqueness.Geometry.CompactBundleL2Space
import YangMillsUniqueness.Geometry.CompactBundleIntrinsicL2Space

/-! The SAME proper H1 gauge zero-form has a native L2 reference
covariant derivative. The reference is the actual constructed total
principal potential; no source, affine equation or PDE is a premise. -/
namespace YangMillsUniqueness.Geometry.CocycleGaugeReferenceDerivative
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem cancellation_algebra {R : Type*} [Ring R] (K Ki dK dKi q dq AL AR : R)
    (hK : Ki*K=1) (hInv : dKi=-(Ki*dK*Ki)) (hA : AL=-(dK*Ki)+K*AR*Ki) :
    (dK*q*Ki+K*dq*Ki+K*q*dKi)+AL*(K*q*Ki)-(K*q*Ki)*AL=
      K*(dq+AR*q-q*AR)*Ki := by
  have hc (X : R) : Ki*(K*X)=X := by rw [←mul_assoc,hK,one_mul]
  rw [hInv,hA]
  simp only [add_mul,sub_mul,mul_add,mul_sub,mul_neg,neg_mul,mul_assoc,hc]
  noncomm_ring

theorem action_covariant {rank : ℕ} (L : Domain →L[ℝ] Domain)
    (D A : CoefficientFiber rank) (q : MatrixFiber rank) :
    NonlinearChartDifferential.action L (WithLp.toLp 2 (fun a => D a+A a*q-q*A a))=
      WithLp.toLp 2 (fun a => NonlinearChartDifferential.action L D a+
        NonlinearChartDifferential.action L A a*q-q*NonlinearChartDifferential.action L A a) := by
  have he : WithLp.toLp 2 (fun a => D a+A a*q-q*A a)=D-GaugeGradientBound.firstOrder q A A := by
    apply PiLp.ext
    intro a
    change D a+A a*q-q*A a=D a-(q*A a-A a*q)
    abel
  rw [he,←NonlinearChartDifferential.actionL_apply,map_sub,
    NonlinearChartDifferential.actionL_apply,NonlinearChartDifferential.actionL_apply,
    ChartSobolevGauge.action_firstOrder]
  apply PiLp.ext
  intro a
  change NonlinearChartDifferential.action L D a-(q*NonlinearChartDifferential.action L A a-
    NonlinearChartDifferential.action L A a*q)=NonlinearChartDifferential.action L D a+
      NonlinearChartDifferential.action L A a*q-q*NonlinearChartDifferential.action L A a
  abel

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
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
local notation "partition" => CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber)
local notation "subordinate" => CompactReferenceDerivative.partition_frames (rank := rank) (E := AmbientFiber)
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c

def reference (i : J) : Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) :=
  BundleFiniteCurvatureConnection.referenceLp G datum i

def referenceForm (i : J) (x : M) : TangentSpace I x →L[ℝ] MatrixFiber rank :=
  PrincipalReferenceOneForm.form datum partition i x

def native (S : CocycleProperH1Gauge.Space G c) (i : J) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U) :=
  (localGauge S i).derivative-
    OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable (localGauge S i).value.val)
      ((localGauge S i).value.property.mono fun _ hx => G.orthogonal _ hx) (reference G c i) (reference G c i)

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem native_class_ae (S : CocycleProperH1Gauge.Space G c) (i : J) :
    ∀ᵐ x ∂domainMeasure (patches i).U,∀ a : Fin 4,native G c S i x a=
      (localGauge S i).derivative x a+reference G c i x a*(localGauge S i).value.val x-
        (localGauge S i).value.val x*reference G c i x a := by
  filter_upwards [Lp.coeFn_sub (localGauge S i).derivative
      (OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable (localGauge S i).value.val)
        ((localGauge S i).value.property.mono fun _ hx => G.orthogonal _ hx) (reference G c i) (reference G c i)),
    OrthogonalLpAction.firstOrder_ae (Lp.aestronglyMeasurable (localGauge S i).value.val)
      ((localGauge S i).value.property.mono fun _ hx => G.orthogonal _ hx) (reference G c i) (reference G c i)] with x hn hf
  intro a
  change native G c S i x=_ at hn
  rw [hn]
  change (localGauge S i).derivative x a-
    OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable (localGauge S i).value.val)
      ((localGauge S i).value.property.mono fun _ hx => G.orthogonal _ hx)
      (reference G c i) (reference G c i) x a = _
  rw [hf a]
  abel

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem native_ae (S : CocycleProperH1Gauge.Space G c) (i : J) :
    ∀ᵐ x ∂domainMeasure (patches i).U,∀ a : Fin 4,native G c S i x a=
      (localGauge S i).derivative x a+
        BundleFiniteCurvatureConnection.reference G datum i x a*(localGauge S i).value.val x-
        (localGauge S i).value.val x*BundleFiniteCurvatureConnection.reference G datum i x a := by
  filter_upwards [native_class_ae G c S i,BundleFiniteCurvatureConnection.referenceLp_ae G datum i] with x hn hr
  intro a
  rw [hn a]
  change reference G c i x=_ at hr
  rw [hr]

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in

theorem norm_native_le (S : CocycleProperH1Gauge.Space G c) (i : J) :
    ‖native G c S i‖≤‖(localGauge S i).derivative‖+2*‖reference G c i‖ :=
  (norm_sub_le _ _).trans (by
    have h := OrthogonalLpAction.norm_firstOrder_le (Lp.aestronglyMeasurable (localGauge S i).value.val)
      ((localGauge S i).value.property.mono fun _ hx => G.orthogonal _ hx) (reference G c i) (reference G c i)
    linarith)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem reference_form_ae (i : J) : ∀ᵐ y ∂domainMeasure (patches i).U,∀ a : Fin 4,
    reference G c i y a=referenceForm G c i ((chartAt Domain (centers i)).symm y)
      (frame (centers i) ((chartAt Domain (centers i)).symm y) a) := by
  filter_upwards [BundleFiniteCurvatureConnection.referenceLp_ae G datum i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  intro a
  exact (congrArg (fun X : CoefficientFiber rank => X a) he).trans
    (PrincipalReferenceOneForm.coordinates datum partition subordinate i (centers i)
      (BundleFiniteCurvatureConnection.compact_reference_domain i ((patches i).patch_compact hy)) a).symm

section Overlap
variable {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)

def leftReference : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (reference G c i)

def rightReference : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (reference G c j)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem leftReference_ae : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    leftReference G c o y a=referenceForm G c i ((chartAt Domain o.center).symm y)
      (frame o.center ((chartAt Domain o.center).symm y) a) := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.leftWindow
      (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (reference G c i),
    (NonlinearChartRestriction.quasiFrom o.leftWindow (Measure.restrict_mono o.left_image le_rfl)).ae
      (reference_form_ae G c i),ae_restrict_mem o.open_patch.measurableSet] with y hp hf hy
  intro a
  change leftReference G c o y=_ at hp
  rw [hp,NonlinearChartDifferential.action_apply,GeometricPhysicalConnectionOverlap.left_frame G c o hy a,map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro k _
  have he := hf k
  change reference G c i (NonlinearChartMeasure.point o.leftChart y) k=
    referenceForm G c i ((chartAt Domain (centers i)).symm (NonlinearChartMeasure.point o.leftChart y))
      (frame (centers i) ((chartAt Domain (centers i)).symm (NonlinearChartMeasure.point o.leftChart y)) k) at he
  rw [GeometricPhysicalConnectionOverlap.left_point G c o hy] at he
  exact congrArg (fun Z : MatrixFiber rank => (fderiv ℝ o.leftChart y (EuclideanSpace.single a 1)) k • Z) he

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem rightReference_ae : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    rightReference G c o y a=referenceForm G c j ((chartAt Domain o.center).symm y)
      (frame o.center ((chartAt Domain o.center).symm y) a) := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.rightWindow
      (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (reference G c j),
    (NonlinearChartRestriction.quasiFrom o.rightWindow (Measure.restrict_mono o.right_image le_rfl)).ae
      (reference_form_ae G c j),ae_restrict_mem o.open_patch.measurableSet] with y hp hf hy
  intro a
  change rightReference G c o y=_ at hp
  rw [hp,NonlinearChartDifferential.action_apply,GeometricPhysicalConnectionOverlap.right_frame G c o hy a,map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro k _
  have he := hf k
  change reference G c j (NonlinearChartMeasure.point o.rightChart y) k=
    referenceForm G c j ((chartAt Domain (centers j)).symm (NonlinearChartMeasure.point o.rightChart y))
      (frame (centers j) ((chartAt Domain (centers j)).symm (NonlinearChartMeasure.point o.rightChart y)) k) at he
  rw [GeometricPhysicalConnectionOverlap.right_point G c o hy] at he
  exact congrArg (fun Z : MatrixFiber rank => (fderiv ℝ o.rightChart y (EuclideanSpace.single a 1)) k • Z) he

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem reference_affine_ae : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    leftReference G c o y a=
      -(fderiv ℝ (GeometricPhysicalConnectionOverlap.transition G c o) y (EuclideanSpace.single a 1)*
        MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o y))+
      GeometricPhysicalConnectionOverlap.transition G c o y*rightReference G c o y a*
        MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o y) := by
  filter_upwards [leftReference_ae G c o,rightReference_ae G c o,ae_restrict_mem o.open_patch.measurableSet] with y hl hr hy
  intro a
  rw [hl a,hr a]
  have he := PrincipalReferenceOneForm.affine datum partition subordinate j i o.center
    (GeometricPhysicalConnectionOverlap.source_subset G c o hy) (frame o.center ((chartAt Domain o.center).symm y) a)
  rw [PrincipalReferenceOneForm.pure_coordinates datum j i o.center (GeometricPhysicalConnectionOverlap.source_subset G c o hy) a] at he
  exact he

def leftNative (S : CocycleProperH1Gauge.Space G c) : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (native G c S i)

def rightNative (S : CocycleProperH1Gauge.Space G c) : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (native G c S j)

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem leftNative_ae (S : CocycleProperH1Gauge.Space G c) : ∀ᵐ x ∂domainMeasure o.U,∀ a : Fin 4,
    leftNative G c o S x a=
      NonlinearChartDifferential.action (fderiv ℝ o.leftChart x) ((localGauge S i).derivative (o.leftChart x)) a+
        leftReference G c o x a*(localGauge S i).value.val (o.leftChart x)-
          (localGauge S i).value.val (o.leftChart x)*leftReference G c o x a := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.leftWindow (Measure.restrict_mono o.left_image le_rfl)
      2 (by norm_num) (native G c S i),
    NonlinearChartDifferential.pullL_ae o.leftWindow (Measure.restrict_mono o.left_image le_rfl)
      2 (by norm_num) (reference G c i),
    (NonlinearChartRestriction.quasiFrom o.leftWindow (Measure.restrict_mono o.left_image le_rfl)).ae
      (native_class_ae G c S i),ae_restrict_mem o.open_patch.measurableSet] with x hp hr hn hx
  intro a
  change leftNative G c o S x=NonlinearChartDifferential.action (fderiv ℝ o.leftChart x)
    (native G c S i (NonlinearChartMeasure.point o.leftChart x)) at hp
  change leftReference G c o x=NonlinearChartDifferential.action (fderiv ℝ o.leftChart x)
    (reference G c i (NonlinearChartMeasure.point o.leftChart x)) at hr
  have he : native G c S i (NonlinearChartMeasure.point o.leftChart x)=WithLp.toLp 2
      (fun a => (localGauge S i).derivative (NonlinearChartMeasure.point o.leftChart x) a+
        reference G c i (NonlinearChartMeasure.point o.leftChart x) a*(localGauge S i).value.val (NonlinearChartMeasure.point o.leftChart x)-
        (localGauge S i).value.val (NonlinearChartMeasure.point o.leftChart x)*reference G c i (NonlinearChartMeasure.point o.leftChart x) a) :=
    PiLp.ext hn
  rw [hp,he,action_covariant,←hr,NonlinearChartMeasure.point_eq o.leftChart (o.leftWindow.patch_source hx)]

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem rightNative_ae (S : CocycleProperH1Gauge.Space G c) : ∀ᵐ x ∂domainMeasure o.U,∀ a : Fin 4,
    rightNative G c o S x a=
      NonlinearChartDifferential.action (fderiv ℝ o.rightChart x) ((localGauge S j).derivative (o.rightChart x)) a+
        rightReference G c o x a*(localGauge S j).value.val (o.rightChart x)-
          (localGauge S j).value.val (o.rightChart x)*rightReference G c o x a := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.rightWindow (Measure.restrict_mono o.right_image le_rfl)
      2 (by norm_num) (native G c S j),
    NonlinearChartDifferential.pullL_ae o.rightWindow (Measure.restrict_mono o.right_image le_rfl)
      2 (by norm_num) (reference G c j),
    (NonlinearChartRestriction.quasiFrom o.rightWindow (Measure.restrict_mono o.right_image le_rfl)).ae
      (native_class_ae G c S j),ae_restrict_mem o.open_patch.measurableSet] with x hp hr hn hx
  intro a
  change rightNative G c o S x=NonlinearChartDifferential.action (fderiv ℝ o.rightChart x)
    (native G c S j (NonlinearChartMeasure.point o.rightChart x)) at hp
  change rightReference G c o x=NonlinearChartDifferential.action (fderiv ℝ o.rightChart x)
    (reference G c j (NonlinearChartMeasure.point o.rightChart x)) at hr
  have he : native G c S j (NonlinearChartMeasure.point o.rightChart x)=WithLp.toLp 2
      (fun a => (localGauge S j).derivative (NonlinearChartMeasure.point o.rightChart x) a+
        reference G c j (NonlinearChartMeasure.point o.rightChart x) a*(localGauge S j).value.val (NonlinearChartMeasure.point o.rightChart x)-
        (localGauge S j).value.val (NonlinearChartMeasure.point o.rightChart x)*reference G c j (NonlinearChartMeasure.point o.rightChart x) a) :=
    PiLp.ext hn
  rw [hp,he,action_covariant,←hr,NonlinearChartMeasure.point_eq o.rightChart (o.rightWindow.patch_source hx)]

section CommonBall
variable (y : Domain) {bL bR : Domain} {rL rR : ℝ}
  (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hrL : 0<rL) (hrR : 0<rR)
local notation "ν" => domainMeasure (ball y d.radius)
local notation "within" => BundleOverlapBallRefinement.window_subset o y bL bR rL rR d
local notation "Kdata" => GeometricSpatialOverlapGauge.principalGauge G c o y d
local notation "Kraw" => GeometricPhysicalConnectionOverlap.transition G c o

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem transition_inverse_derivative_ae : ∀ᵐ x ∂ν,∀ a : Fin 4,
    MatrixFiber.transpose (fderiv ℝ Kraw x (EuclideanSpace.single a 1))=
      -(MatrixFiber.transpose (Kraw x)*fderiv ℝ Kraw x (EuclideanSpace.single a 1)*MatrixFiber.transpose (Kraw x)) := by
  filter_upwards [OpenGaugeTangency.inverse_direction isOpen_ball (Kdata).value.val (Kdata).derivative
      (Kdata).weak_gradient (Kdata).orthogonal,
    GeometricSpatialOverlapGauge.principal_value_ae G c o y d,
    GeometricSpatialOverlapGauge.principal_derivative_ae G c o y d] with x hi hv hd
  intro a
  simpa only [hv,hd a] using hi a

include hBL hBR hrL hrR in
theorem common_native_covariance (S : CocycleProperH1Gauge.Space G c) : ∀ᵐ x ∂ν,∀ a : Fin 4,
    leftNative G c o S x a=Kraw x*rightNative G c o S x a*MatrixFiber.transpose (Kraw x) := by
  filter_upwards [OpenBallRestriction.transfer_ae within (leftNative_ae G c o S),
    OpenBallRestriction.transfer_ae within (rightNative_ae G c o S),
    CocycleProperH1Gauge.common_gradient_ae G c o y d hBL hBR hrL hrR S,
    OpenBallRestriction.transfer_ae within (CocycleProperH1Gauge.localGauge_overlap_ae G c o S),
    OpenBallRestriction.transfer_ae within (reference_affine_ae G c o),
    transition_inverse_derivative_ae G c o y d,ae_restrict_mem isOpen_ball.measurableSet] with x hl hr hd hq ha hi hx
  intro a
  rw [hl a,hr a,hq,hd a]
  exact cancellation_algebra (Kraw x) (MatrixFiber.transpose (Kraw x))
    (fderiv ℝ Kraw x (EuclideanSpace.single a 1)) (MatrixFiber.transpose (fderiv ℝ Kraw x (EuclideanSpace.single a 1)))
    ((localGauge S j).value.val (o.rightChart x))
    (NonlinearChartDifferential.action (fderiv ℝ o.rightChart x) ((localGauge S j).derivative (o.rightChart x)) a)
    (leftReference G c o x a) (rightReference G c o x a)
    (G.left_inverse (GeometricPhysicalConnectionOverlap.transition_group G c o (within hx))) (hi a) (ha a)

end CommonBall

/-- Countable open locality promotes the actual common-ball law to
every admitted overlap. No uncountable common null set is taken. -/
theorem native_covariance (S : CocycleProperH1Gauge.Space G c) : ∀ᵐ x ∂domainMeasure o.U,∀ a : Fin 4,
    leftNative G c o S x a=GeometricPhysicalConnectionOverlap.transition G c o x*rightNative G c o S x a*
      MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x) := by
  apply OpenDomainAE.of_open_neighborhoods volume
  intro x hx
  obtain ⟨rL,hrL,hBL⟩ := Metric.mem_nhds_iff.mp ((patches i).open_patch.mem_nhds (o.left_image ⟨x,hx,rfl⟩))
  obtain ⟨rR,hrR,hBR⟩ := Metric.mem_nhds_iff.mp ((patches j).open_patch.mem_nhds (o.right_image ⟨x,hx,rfl⟩))
  let d := BundleOverlapBallRefinement.choose o x (o.leftChart x) (o.rightChart x) rL rR hx
    (mem_ball_self hrL) (mem_ball_self hrR)
  exact ⟨ball x d.radius,isOpen_ball,mem_ball_self d.positive,
    common_native_covariance G c o x d hBL hBR hrL hrR S⟩

theorem overlap_eq (S : CocycleProperH1Gauge.Space G c) :
    BundleAtlasL2Space.leftMap centers patches frames ⟨i,j,o⟩ (native G c S i)=
      BundleAtlasL2Space.rightMap centers patches frames ⟨i,j,o⟩ (native G c S j) := by
  letI := o.frame_mem
  apply Lp.ext
  filter_upwards [BundleFrameLpTransport.transport_ae (frames i) o.frame o.leftWindow
      (chartAt Domain o.center).symm o.left_base o.left_frame_domain (Measure.restrict_mono o.left_image le_rfl) (native G c S i),
    BundleFrameLpTransport.transport_ae (frames j) o.frame o.rightWindow
      (chartAt Domain o.center).symm o.right_base o.right_frame_domain (Measure.restrict_mono o.right_image le_rfl) (native G c S j),
    NonlinearChartDifferential.pullL_ae o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (native G c S i),
    NonlinearChartDifferential.pullL_ae o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (native G c S j),
    native_covariance G c o S,ae_restrict_mem o.open_patch.measurableSet] with x hl hr hpl hpr hn hx
  change leftNative G c o S x=_ at hpl
  change rightNative G c o S x=_ at hpr
  apply PiLp.ext
  intro a
  have hfi := (o.left_frame_domain (o.compact_left (o.patch_compact hx))).1
  have hfj := (o.right_frame_domain (o.compact_right (o.patch_compact hx))).1
  have hff := (o.left_frame_domain (o.compact_left (o.patch_compact hx))).2
  have hL : BundleAtlasL2Space.leftMap centers patches frames ⟨i,j,o⟩ (native G c S i) x a=
      (frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x) (leftNative G c o S x a) := by
    change BundleFrameLpTransport.transport (frames i) o.frame o.leftWindow (chartAt Domain o.center).symm
      o.left_base o.left_frame_domain (Measure.restrict_mono o.left_image le_rfl) (native G c S i) x a=_
    rw [hl,←hpl]
    rfl
  have hR : BundleAtlasL2Space.rightMap centers patches frames ⟨i,j,o⟩ (native G c S j) x a=
      (frames j).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x) (rightNative G c o S x a) := by
    change BundleFrameLpTransport.transport (frames j) o.frame o.rightWindow (chartAt Domain o.center).symm
      o.right_base o.right_frame_domain (Measure.restrict_mono o.right_image le_rfl) (native G c S j) x a=_
    rw [hr,←hpr]
    rfl
  have hp := (datum).action j i ((chartAt Domain o.center).symm x) ⟨hfj,hfi⟩ (rightNative G c o S x a)
  have hc : leftNative G c o S x a=(frames j).coordChangeL ℝ (frames i) ((chartAt Domain o.center).symm x)
      (rightNative G c o S x a) := (hn a).trans hp.symm
  calc
    _ = _ := hL
    _ = (frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x)
        ((frames j).coordChangeL ℝ (frames i) ((chartAt Domain o.center).symm x) (rightNative G c o S x a)) :=
      congrArg ((frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x)) hc
    _ = (frames j).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm x) (rightNative G c o S x a) :=
      (BundleFrameCocycle.coordinate (frames j) (frames i) o.frame hfj hfi hff (rightNative G c o S x a)).symm
    _ = _ := hR.symm

end Overlap

/-- Genuine compatible L2 one-form classes from the actual covariant
derivatives. Every overlap constraint is proved, not supplied. -/
def atlas (S : CocycleProperH1Gauge.Space G c) : CompactBundleL2Space.Space (rank := rank) (E := AmbientFiber) := by
  refine ⟨WithLp.toLp 2 (fun i : J => native G c S i),?_⟩
  apply (CompatibleHilbertAtlas.mem_compatible_iff _ _ _ _ _ _ _).mpr
  rintro ⟨i,j,o⟩
  exact overlap_eq G c o S

theorem atlas_localValue (S : CocycleProperH1Gauge.Space G c) (i : J) :
    CompactBundleL2Space.localValue (rank := rank) (E := AmbientFiber) i (atlas G c S)=native G c S i := rfl

def form (S : CocycleProperH1Gauge.Space G c) (x : M) : TangentSpace I x →L[ℝ] AmbientFiber x :=
  CompactBundleL2Space.representative (rank := rank) (E := AmbientFiber) (atlas G c S) x

theorem form_coefficients (S : CocycleProperH1Gauge.Space G c) (i : J) :
    ∀ᵐ y ∂domainMeasure (patches i).U,∀ a : Fin 4,
      BundleOneFormCoordinates.coefficients (frames i) (centers i) (form G c S) y a=native G c S i y a :=
  CompactBundleL2Space.representative_coefficients (rank := rank) (E := AmbientFiber) (atlas G c S) i

theorem norm_atlas_sq (S : CocycleProperH1Gauge.Space G c) :
    ‖atlas G c S‖^2=∑ i : J,‖native G c S i‖^2 :=
  BundleAtlasL2Space.norm_sq centers patches frames (atlas G c S)

theorem norm_atlas_sq_le (S : CocycleProperH1Gauge.Space G c) :
    ‖atlas G c S‖^2≤∑ i : J,(‖(localGauge S i).derivative‖+2*‖reference G c i‖)^2 := by
  rw [norm_atlas_sq]
  apply Finset.sum_le_sum
  intro i _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_native_le G c S i)

local notation "orthogonal" => CompactPrincipalReference.orthogonal_changes G datum

def intrinsic (S : CocycleProperH1Gauge.Space G c) : CompactBundleIntrinsicL2Space.Space orthogonal :=
  CompactBundleIntrinsicL2Space.equivalence orthogonal (atlas G c S)

theorem intrinsic_form_eq (S : CocycleProperH1Gauge.Space G c) :
    CompactBundleIntrinsicL2Space.representative orthogonal (intrinsic G c S)=form G c S := by
  funext x
  change CompactBundleL2Space.representative (rank := rank) (E := AmbientFiber)
    ((CompactBundleIntrinsicL2Space.equivalence orthogonal).symm
      (CompactBundleIntrinsicL2Space.equivalence orthogonal (atlas G c S))) x=_
  rw [(CompactBundleIntrinsicL2Space.equivalence orthogonal).symm_apply_apply]
  rfl

/-- The same global covariant derivative is a genuine intrinsic L2
one-form: its norm is the single actual Riemannian-volume integral. -/
theorem intrinsic_norm_sq_eq_integral (S : CocycleProperH1Gauge.Space G c) :
    ‖intrinsic G c S‖^2=∫ x,CompactReferenceMetric.oneDensity (rank := rank) (form G c S) x
      ∂RiemannianVolume.volume := by
  rw [CompactBundleIntrinsicL2Space.norm_sq_eq_integral,intrinsic_form_eq]

theorem intrinsic_energy_integrable (S : CocycleProperH1Gauge.Space G c) :
    Integrable (CompactReferenceMetric.oneDensity (rank := rank) (form G c S)) RiemannianVolume.volume := by
  unfold CompactReferenceMetric.oneDensity
  simpa only [intrinsic_form_eq] using
    CompactBundleIntrinsicL2Space.integral_integrable orthogonal (intrinsic G c S) (intrinsic G c S)

end
end YangMillsUniqueness.Geometry.CocycleGaugeReferenceDerivative
