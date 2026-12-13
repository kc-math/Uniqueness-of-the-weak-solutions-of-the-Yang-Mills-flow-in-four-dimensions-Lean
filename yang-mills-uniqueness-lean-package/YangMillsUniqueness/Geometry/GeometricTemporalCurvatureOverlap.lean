import YangMillsUniqueness.Geometry.GeometricBallTemporalCoulomb
import YangMillsUniqueness.Geometry.BundleFrameCocycle
import YangMillsUniqueness.Gauge.C2ChartTensorConjugation
import YangMillsUniqueness.Analysis.ConstructedGaugeChartSobolev

/-! Actual fixed-time overlap covariance of the same constructed curvature.
The physical two-form compatibility comes from the global compatible atlas;
the temporal gauges and both chart Jacobians are genuine constructed fields. -/
namespace YangMillsUniqueness.Geometry.GeometricTemporalCurvatureOverlap
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

section NodePullback
variable {n : ℕ} {x₀ : Domain} {s T ρ : ℝ} {H : ClosedMatrixGroup n} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber n) 2 (domainMeasure (ball x₀ s)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber n) 2 (domainMeasure (ball x₀ s)))}
  {S₀ : Lp (MatrixFiber n) 2 (domainMeasure (ball x₀ s))}
  {W : Lp (Lp (CoefficientFiber n) 2 (domainMeasure (ball x₀ s))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output H x₀ s T ρ hT A F S₀ W)
  (w : C2ChartCoefficients.Window2) (hw : w.toWindow.image⊆ball x₀ s) (hs : 0<s)

include hs in
theorem node_pull_ae (t : Icc (0 : ℝ) T) : ∀ᵐ y ∂w.sourceMeasure,∀ a b : Fin 4,
    C2ChartOneForm.principalPull w hw ((O.node t).connection.curvature) y a b=
      MatrixFiber.transpose (ConstructedGaugeChart.gauge w.toWindow O t y)*
        C2ChartOneForm.principalPull w hw (F t) y a b*
        ConstructedGaugeChart.gauge w.toWindow O t y := by
  let R := ConstructedGaugeChartSobolev.sourceGauge O t
  let Q := ChartSobolevGauge.pull w.toWindow hw hs R
  have he : C2ChartOneForm.principalPull w hw ((O.node t).connection.curvature)=
      TensorCurvatureTransfer.conjugate Q.value.val
        (C2ChartOneForm.principalPull w hw (F t)) Q.orthogonalValue.property := by
    calc
      _ = C2ChartOneForm.principalPull w hw
          (TensorCurvatureTransfer.conjugate (O.node t).gauge.val (F t) (O.node t).orthogonal.property) :=
        congrArg (fun X => C2ChartOneForm.principalPull w hw X) (O.curvature t)
      _ = _ := C2ChartTensorConjugation.pull_conjugate w hw hs R (F t)
  filter_upwards [TensorCurvatureTransfer.conjugate_ae Q.value.val
      (C2ChartOneForm.principalPull w hw (F t)) Q.orthogonalValue.property,
    ChartSobolevGauge.pull_value_ae w.toWindow hw hs R,
    ConstructedGaugeChart.ae_from w.toWindow hw (ConstructedCoulombPointwise.gauge_ae O t)] with y hc hQ hS
  change Q.value.val y=(O.node t).gauge.val (NonlinearChartMeasure.point w.chart y) at hQ
  change ConstructedGaugeChart.gauge w.toWindow O t y=
    (O.node t).gauge.val (NonlinearChartMeasure.point w.chart y) at hS
  have hv : C2ChartOneForm.principalPull w hw ((O.node t).connection.curvature) y=
      TensorCurvatureTransfer.action (Q.value.val y) (C2ChartOneForm.principalPull w hw (F t) y) :=
    (congrArg (fun X : Lp (TensorFiber n) 2 w.sourceMeasure => X y) he).trans hc
  intro a b
  have hv' := congrArg (fun X : TensorFiber n => X a b) hv
  change C2ChartOneForm.principalPull w hw ((O.node t).connection.curvature) y a b=
    MatrixFiber.transpose (Q.value.val y)*C2ChartOneForm.principalPull w hw (F t) y a b*Q.value.val y at hv'
  rw [hQ,←hS] at hv'
  exact hv'

end NodePullback

private theorem overlap_identity {n : ℕ} (S R K L F : MatrixFiber n)
    (hS : S*MatrixFiber.transpose S=1) (hK : MatrixFiber.transpose K*K=1)
    (hF : L=K*F*MatrixFiber.transpose K) :
    MatrixFiber.transpose R*F*R=
      MatrixFiber.transpose (MatrixFiber.transpose S*K*R)*
        (MatrixFiber.transpose S*L*S)*(MatrixFiber.transpose S*K*R) := by
  have hs (X : MatrixFiber n) : S*(MatrixFiber.transpose S*X)=X := by
    rw [←mul_assoc,hS,one_mul]
  have hk (X : MatrixFiber n) : MatrixFiber.transpose K*(K*X)=X := by
    rw [←mul_assoc,hK,one_mul]
  rw [hF]
  simp only [MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose,mul_assoc,hs,hk]

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
abbrev Overlap (i j : Index G c) := BundleAtlasH1Space.Overlap
  (CompactBundleCover.centers (rank := rank) (E := CocycleCanonicalFrames.Ambient G c))
  (CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c))
  (CompactBundleCover.frames (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)) i j
variable {i j : Index G c} (o : Overlap G c i j)
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local notation "μ" => domainMeasure o.U
local instance overlapFrame : MemTrivializationAtlas o.frame := o.frame_mem

def principalTransition (y : Domain) : MatrixFiber rank :=
  (CocycleCanonicalFrames.frameData G c).transition j i ((chartAt Domain o.center).symm y)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem principalTransition_mem : ∀ᵐ y ∂μ,principalTransition G c o y∈G.carrier := by
  filter_upwards [ae_restrict_mem o.open_patch.measurableSet] with y hy
  exact (CocycleCanonicalFrames.frameData G c).group_mem j i _
    ⟨(o.right_frame_domain (o.compact_right (o.patch_compact hy))).1,
      (o.left_frame_domain (o.compact_left (o.patch_compact hy))).1⟩

def parentLeft (F : Curvature G c) : Lp (TensorFiber rank) 2 μ :=
  CompactChartOperator.pullL o.leftWindow (C2ChartCoefficients.principalField wL)
    (C2ChartCoefficients.principalField_continuousOn wL)
    (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num)
    (CocycleIntrinsicTwoFormL2Space.localValue G c i F)

def parentRight (F : Curvature G c) : Lp (TensorFiber rank) 2 μ :=
  CompactChartOperator.pullL o.rightWindow (C2ChartCoefficients.principalField wR)
    (C2ChartCoefficients.principalField_continuousOn wR)
    (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num)
    (CocycleIntrinsicTwoFormL2Space.localValue G c j F)

omit [T2Space M] in
theorem parent_transition_ae (F : Curvature G c) : ∀ᵐ y ∂μ,∀ a b : Fin 4,
    parentLeft G c o F y a b=
      principalTransition G c o y*parentRight G c o F y a b*
        MatrixFiber.transpose (principalTransition G c o y) := by
  let Z := ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F).val.val
  have he := BundleAtlasL2TensorSpace.overlap centers patches frames Z ⟨i,j,o⟩
  have hl := BundleTwoTensorLpTransport.transport_ae (frames i) o.frame wL
    (chartAt Domain o.center).symm o.left_base o.left_frame_domain
    (Measure.restrict_mono o.left_image le_rfl)
    (CocycleIntrinsicTwoFormL2Space.localValue G c i F)
  have hr := BundleTwoTensorLpTransport.transport_ae (frames j) o.frame wR
    (chartAt Domain o.center).symm o.right_base o.right_frame_domain
    (Measure.restrict_mono o.right_image le_rfl)
    (CocycleIntrinsicTwoFormL2Space.localValue G c j F)
  have hL := CompactChartOperator.pullL_ae o.leftWindow (C2ChartCoefficients.principalField wL)
    (C2ChartCoefficients.principalField_continuousOn wL)
    (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num)
    (CocycleIntrinsicTwoFormL2Space.localValue G c i F)
  have hR := CompactChartOperator.pullL_ae o.rightWindow (C2ChartCoefficients.principalField wR)
    (C2ChartCoefficients.principalField_continuousOn wR)
    (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num)
    (CocycleIntrinsicTwoFormL2Space.localValue G c j F)
  filter_upwards [hl,hr,hL,hR,ae_restrict_mem o.open_patch.measurableSet] with y hl hr hL hR hy
  intro a b
  have hxi := (o.left_frame_domain (o.compact_left (o.patch_compact hy))).1
  have hxj := (o.right_frame_domain (o.compact_right (o.patch_compact hy))).1
  have hxf := (o.left_frame_domain (o.compact_left (o.patch_compact hy))).2
  have hcoords : (frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm y)
      (parentLeft G c o F y a b)=
    (frames j).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm y)
      (parentRight G c o F y a b) := by
    change parentLeft G c o F y=_ at hL
    change parentRight G c o F y=_ at hR
    rw [hL,hR]
    calc
      _ = BundleAtlasL2TensorSpace.leftMap centers patches frames ⟨i,j,o⟩
          (BundleAtlasL2TensorSpace.localValue centers patches frames i Z) y a b := (hl a b).symm
      _ = BundleAtlasL2TensorSpace.rightMap centers patches frames ⟨i,j,o⟩
          (BundleAtlasL2TensorSpace.localValue centers patches frames j Z) y a b :=
        congrArg (fun X : Lp (TensorFiber rank) 2 μ => X y a b) he
      _ = _ := hr a b
  have hp : parentLeft G c o F y a b=
      (frames j).coordChangeL ℝ (frames i) ((chartAt Domain o.center).symm y)
        (parentRight G c o F y a b) := by
    apply ((frames i).coordChangeL ℝ o.frame ((chartAt Domain o.center).symm y)).injective
    rw [hcoords]
    exact BundleFrameCocycle.coordinate (frames j) (frames i) o.frame hxj hxi hxf _
  exact hp.trans ((CocycleCanonicalFrames.frameData G c).action j i _ ⟨hxj,hxi⟩ _)

variable {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches j).U)
  (hwL : o.leftWindow.image⊆ball bL rL) (hwR : o.rightWindow.image⊆ball bR rR)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : GeometricBallTemporalCoulomb.Output G c i hBL u hT PL)
  (V : GeometricBallTemporalCoulomb.Output G c j hBR u hT PR)

def leftCurvature (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 μ :=
  C2ChartOneForm.principalPull wL hwL ((U.node t).connection.curvature)

def rightCurvature (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 μ :=
  C2ChartOneForm.principalPull wR hwR ((V.node t).connection.curvature)

def overlap (t : ℝ) (y : Domain) : MatrixFiber rank :=
  MatrixFiber.transpose (ConstructedGaugeChart.gauge o.leftWindow U t y)*principalTransition G c o y*
    ConstructedGaugeChart.gauge o.rightWindow V t y

include hwL hwR in
theorem overlap_mem (t : Icc (0 : ℝ) T) :
    ∀ᵐ y ∂μ,overlap G c o hBL hBR u U V t y∈G.carrier := by
  filter_upwards [principalTransition_mem G c o,
    ConstructedGaugeChart.ae_all_group_constraints o.leftWindow hwL U,
    ConstructedGaugeChart.ae_all_group_constraints o.rightWindow hwR V] with y hk hl hr
  exact G.mul_mem (G.mul_mem (G.transpose_mem (hl t).1) hk) (hr t).1

include hwL hwR in
theorem overlap_orthogonal (t : Icc (0 : ℝ) T) : ∀ᵐ y ∂μ,
    overlap G c o hBL hBR u U V t y*MatrixFiber.transpose (overlap G c o hBL hBR u U V t y)=1 ∧
      MatrixFiber.transpose (overlap G c o hBL hBR u U V t y)*overlap G c o hBL hBR u U V t y=1 :=
  (overlap_mem G c o hBL hBR hwL hwR u U V t).mono fun _ hy => ⟨G.orthogonal _ hy,G.left_inverse hy⟩

theorem physical_left_pull (t : Icc (0 : ℝ) T) :
    C2ChartOneForm.principalPull wL hwL (GeometricPhysicalBallPath.curvaturePath G c i hBL u t)=
      parentLeft G c o ((setting G c).curvature (u.connection t)) := by
  apply Lp.ext
  filter_upwards [CompactChartOperator.pullL_ae o.leftWindow (C2ChartCoefficients.principalField wL)
      (C2ChartCoefficients.principalField_continuousOn wL)
      (NonlinearChartSobolev.image_measure_le o.leftWindow hwL) 2 (by norm_num)
      (GeometricPhysicalBallPath.curvaturePath G c i hBL u t),
    CompactChartOperator.pullL_ae o.leftWindow (C2ChartCoefficients.principalField wL)
      (C2ChartCoefficients.principalField_continuousOn wL)
      (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num)
      (CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (u.connection t))),
    (NonlinearChartRestriction.quasiFrom o.leftWindow (NonlinearChartSobolev.image_measure_le o.leftWindow hwL)).ae
      (GeometricPhysicalBallPath.curvaturePath_ae G c i hBL u t)] with y hl hr hs
  change C2ChartOneForm.principalPull wL hwL (GeometricPhysicalBallPath.curvaturePath G c i hBL u t) y=_ at hl
  change parentLeft G c o ((setting G c).curvature (u.connection t)) y=_ at hr
  exact hl.trans ((congrArg (fun X : TensorFiber rank => C2ChartCoefficients.principalField wL y X) hs).trans hr.symm)

theorem physical_right_pull (t : Icc (0 : ℝ) T) :
    C2ChartOneForm.principalPull wR hwR (GeometricPhysicalBallPath.curvaturePath G c j hBR u t)=
      parentRight G c o ((setting G c).curvature (u.connection t)) := by
  apply Lp.ext
  filter_upwards [CompactChartOperator.pullL_ae o.rightWindow (C2ChartCoefficients.principalField wR)
      (C2ChartCoefficients.principalField_continuousOn wR)
      (NonlinearChartSobolev.image_measure_le o.rightWindow hwR) 2 (by norm_num)
      (GeometricPhysicalBallPath.curvaturePath G c j hBR u t),
    CompactChartOperator.pullL_ae o.rightWindow (C2ChartCoefficients.principalField wR)
      (C2ChartCoefficients.principalField_continuousOn wR)
      (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num)
      (CocycleIntrinsicTwoFormL2Space.localValue G c j ((setting G c).curvature (u.connection t))),
    (NonlinearChartRestriction.quasiFrom o.rightWindow (NonlinearChartSobolev.image_measure_le o.rightWindow hwR)).ae
      (GeometricPhysicalBallPath.curvaturePath_ae G c j hBR u t)] with y hl hr hs
  change C2ChartOneForm.principalPull wR hwR (GeometricPhysicalBallPath.curvaturePath G c j hBR u t) y=_ at hl
  change parentRight G c o ((setting G c).curvature (u.connection t)) y=_ at hr
  exact hl.trans ((congrArg (fun X : TensorFiber rank => C2ChartCoefficients.principalField wR y X) hs).trans hr.symm)

theorem curvature_overlap_ae (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    ∀ᵐ y ∂μ,∀ a b : Fin 4,
      rightCurvature G c o hBR hwR u V t y a b=
        MatrixFiber.transpose (overlap G c o hBL hBR u U V t y)*
          leftCurvature G c o hBL hwL u U t y a b*
          overlap G c o hBL hBR u U V t y := by
  have hPL := physical_left_pull G c o hBL hwL u t
  have hPR := physical_right_pull G c o hBR hwR u t
  filter_upwards [node_pull_ae U wL hwL hrL t,node_pull_ae V wR hwR hrR t,
    parent_transition_ae G c o ((setting G c).curvature (u.connection t)),
    principalTransition_mem G c o,
    ConstructedGaugeChart.ae_all_group_constraints o.leftWindow hwL U] with y hl hr hp hk hS
  intro a b
  let SL := ConstructedGaugeChart.gauge o.leftWindow U t y
  let SR := ConstructedGaugeChart.gauge o.rightWindow V t y
  have hl' : leftCurvature G c o hBL hwL u U t y a b=
      MatrixFiber.transpose SL*parentLeft G c o ((setting G c).curvature (u.connection t)) y a b*SL :=
    (hl a b).trans (congrArg (fun X : MatrixFiber rank => MatrixFiber.transpose SL*X*SL)
      (congrArg (fun X : Lp (TensorFiber rank) 2 μ => X y a b) hPL))
  have hr' : rightCurvature G c o hBR hwR u V t y a b=
      MatrixFiber.transpose SR*parentRight G c o ((setting G c).curvature (u.connection t)) y a b*SR :=
    (hr a b).trans (congrArg (fun X : MatrixFiber rank => MatrixFiber.transpose SR*X*SR)
      (congrArg (fun X : Lp (TensorFiber rank) 2 μ => X y a b) hPR))
  have he := overlap_identity SL SR (principalTransition G c o y)
    (parentLeft G c o ((setting G c).curvature (u.connection t)) y a b)
    (parentRight G c o ((setting G c).curvature (u.connection t)) y a b)
    (hS t).2.1 (G.left_inverse hk) (hp a b)
  exact hr'.trans (he.trans (congrArg
    (fun X : MatrixFiber rank => MatrixFiber.transpose (overlap G c o hBL hBR u U V t y)*X*
      overlap G c o hBL hBR u U V t y) hl'.symm))

end
end YangMillsUniqueness.Geometry.GeometricTemporalCurvatureOverlap
