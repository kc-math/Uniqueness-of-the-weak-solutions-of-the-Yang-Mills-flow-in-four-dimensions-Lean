import YangMillsUniqueness.Geometry.GeometricLocalConnection
import YangMillsUniqueness.Geometry.GeometricTemporalBallFields
import YangMillsUniqueness.Geometry.BundleOverlapWeakH1
import YangMillsUniqueness.Spatial.NonlinearChartDifferential

/-! Actual finite-curvature physical connections satisfy the full affine
law on actual overlap coordinate L2 classes. Both chart differentials
and the derivative of the proper transition are retained. The source
connection has only its original compatible L2 deviation; no physical
spatial H1 or smoothness assumption is added. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalConnectionOverlap
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

local notation "centers" => CompactBundleCover.centers (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "d" => CocycleCanonicalFrames.frameData G c
variable {i j : Index G c}
  (o : BundleAtlasH1Space.Overlap (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
    (CompactBundleCover.centers (rank := rank) (E := CocycleCanonicalFrames.Ambient G c))
    (CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c))
    (CompactBundleCover.frames (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)) i j)

def physical (k : Index G c) (A : Connection G c) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (patches k).U) :=
  BundleFiniteCurvatureConnection.localConnectionLp G d k
    (BundleFiniteCurvatureConnection.coefficient G d A)

def form (k : Index G c) (A : Connection G c) (x : M) : TangentSpace I x →L[ℝ] MatrixFiber rank :=
  BundleFiniteCurvatureConnection.form G d k (BundleFiniteCurvatureConnection.coefficient G d A) x

theorem physical_eq_geometric (k : Index G c) (A : Connection G c) :
    physical G c k A=GeometricLocalConnection.connection G c k ((setting G c).coefficient A) := rfl

theorem physical_form_ae (k : Index G c) (A : Connection G c) :
    ∀ᵐ y ∂domainMeasure (patches k).U,∀ a : Fin 4,
      physical G c k A y a=form G c k A ((chartAt Domain (centers k)).symm y)
        (frame (centers k) ((chartAt Domain (centers k)).symm y) a) := by
  filter_upwards [BundleFiniteCurvatureConnection.localConnectionLp_ae G d k
    (BundleFiniteCurvatureConnection.coefficient G d A),
    BundleFiniteCurvatureConnection.form_coefficients_ae G d k
      (BundleFiniteCurvatureConnection.coefficient G d A)] with y hp hf
  intro a
  exact (congrArg (fun z : CoefficientFiber rank => z a) hp).trans (hf a).symm

def left (A : Connection G c) : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num)
    (physical G c i A)

def right (A : Connection G c) : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) :=
  NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num)
    (physical G c j A)

def transition (y : Domain) : MatrixFiber rank :=
  PrincipalFrameCoordinates.coordinate d j i o.center y

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem source_subset {y : Domain} (hy : y∈o.U) :
    y∈SmoothBundleFrame.source (frames j) (frames i) o.center := by
  have hl := o.compact_left (o.patch_compact hy)
  have hr := o.compact_right (o.patch_compact hy)
  have ht := (o.left_source hl).1
  exact ⟨(chartAt Domain o.center).symm y,
    ⟨(chartAt Domain o.center).map_target ht,(o.right_frame_domain hr).1,(o.left_frame_domain hl).1⟩,
    (chartAt Domain o.center).right_inv ht⟩

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem transition_group {y : Domain} (hy : y∈o.U) : transition G c o y∈G.carrier :=
  (d).group_mem j i _ (SmoothBundleFrame.source_frames (frames j) (frames i) o.center (source_subset G c o hy))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem transition_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (transition G c o) o.U :=
  (PrincipalFrameCoordinates.smooth d j i o.center).mono (fun _ hy => source_subset G c o hy)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem left_point {y : Domain} (hy : y∈o.U) :
    (chartAt Domain (centers i)).symm (NonlinearChartMeasure.point o.leftChart y)=(chartAt Domain o.center).symm y := by
  have hs := o.compact_left (o.patch_compact hy)
  rw [NonlinearChartMeasure.point_eq _ hs,o.left_agrees hs]
  change (chartAt Domain (centers i)).symm ((chartAt Domain (centers i)) ((chartAt Domain o.center).symm y))=_
  exact (chartAt Domain (centers i)).left_inv (o.left_source hs).2

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem right_point {y : Domain} (hy : y∈o.U) :
    (chartAt Domain (centers j)).symm (NonlinearChartMeasure.point o.rightChart y)=(chartAt Domain o.center).symm y := by
  have hs := o.compact_right (o.patch_compact hy)
  rw [NonlinearChartMeasure.point_eq _ hs,o.right_agrees hs]
  change (chartAt Domain (centers j)).symm ((chartAt Domain (centers j)) ((chartAt Domain o.center).symm y))=_
  exact (chartAt Domain (centers j)).left_inv (o.right_source hs).2

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem left_frame {y : Domain} (hy : y∈o.U) (a : Fin 4) :
    frame o.center ((chartAt Domain o.center).symm y) a=
      ∑ k : Fin 4,(fderiv ℝ o.leftChart y (EuclideanSpace.single a 1)) k •
        frame (centers i) ((chartAt Domain o.center).symm y) k := by
  have hs := o.compact_left (o.patch_compact hy)
  have ht := o.left_source hs
  have he := BundleOneFormTransition.tangent_frame_expansion o.center (centers i)
    ((chartAt Domain o.center).map_target ht.1) ht.2 a
  have hlocal : (o.leftChart : Domain → Domain)=ᶠ[𝓝 y] ManifoldSobolevChart.transition o.center (centers i) :=
    Filter.Eventually.mono (o.leftChart.open_source.mem_nhds hs) (fun _ hz => o.left_agrees hz)
  rw [(chartAt Domain o.center).right_inv ht.1,←hlocal.fderiv_eq] at he
  exact he

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem right_frame {y : Domain} (hy : y∈o.U) (a : Fin 4) :
    frame o.center ((chartAt Domain o.center).symm y) a=
      ∑ k : Fin 4,(fderiv ℝ o.rightChart y (EuclideanSpace.single a 1)) k •
        frame (centers j) ((chartAt Domain o.center).symm y) k := by
  have hs := o.compact_right (o.patch_compact hy)
  have ht := o.right_source hs
  have he := BundleOneFormTransition.tangent_frame_expansion o.center (centers j)
    ((chartAt Domain o.center).map_target ht.1) ht.2 a
  have hlocal : (o.rightChart : Domain → Domain)=ᶠ[𝓝 y] ManifoldSobolevChart.transition o.center (centers j) :=
    Filter.Eventually.mono (o.rightChart.open_source.mem_nhds hs) (fun _ hz => o.right_agrees hz)
  rw [(chartAt Domain o.center).right_inv ht.1,←hlocal.fderiv_eq] at he
  exact he

theorem left_value_ae (A : Connection G c) : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    left G c o A y a=form G c i A ((chartAt Domain o.center).symm y)
      (frame o.center ((chartAt Domain o.center).symm y) a) := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.leftWindow
    (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (physical G c i A),
    (NonlinearChartRestriction.quasiFrom o.leftWindow (Measure.restrict_mono o.left_image le_rfl)).ae
      (physical_form_ae G c i A),ae_restrict_mem o.open_patch.measurableSet] with y hp hf hy
  intro a
  change left G c o A y=_ at hp
  rw [hp,NonlinearChartDifferential.action_apply]
  change (∑ k : Fin 4,(fderiv ℝ o.leftChart y (EuclideanSpace.single a 1)) k •
    physical G c i A (NonlinearChartMeasure.point o.leftChart y) k)=_
  rw [left_frame G c o hy a,map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro k _
  have hk := hf k
  change physical G c i A (NonlinearChartMeasure.point o.leftChart y) k=
    form G c i A ((chartAt Domain (centers i)).symm (NonlinearChartMeasure.point o.leftChart y))
      (frame (centers i) ((chartAt Domain (centers i)).symm (NonlinearChartMeasure.point o.leftChart y)) k) at hk
  rw [left_point G c o hy] at hk
  exact congrArg (fun Z : MatrixFiber rank => (fderiv ℝ o.leftChart y (EuclideanSpace.single a 1)) k • Z) hk

theorem right_value_ae (A : Connection G c) : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    right G c o A y a=form G c j A ((chartAt Domain o.center).symm y)
      (frame o.center ((chartAt Domain o.center).symm y) a) := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.rightWindow
    (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (physical G c j A),
    (NonlinearChartRestriction.quasiFrom o.rightWindow (Measure.restrict_mono o.right_image le_rfl)).ae
      (physical_form_ae G c j A),ae_restrict_mem o.open_patch.measurableSet] with y hp hf hy
  intro a
  change right G c o A y=_ at hp
  rw [hp,NonlinearChartDifferential.action_apply]
  change (∑ k : Fin 4,(fderiv ℝ o.rightChart y (EuclideanSpace.single a 1)) k •
    physical G c j A (NonlinearChartMeasure.point o.rightChart y) k)=_
  rw [right_frame G c o hy a,map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro k _
  have hk := hf k
  change physical G c j A (NonlinearChartMeasure.point o.rightChart y) k=
    form G c j A ((chartAt Domain (centers j)).symm (NonlinearChartMeasure.point o.rightChart y))
      (frame (centers j) ((chartAt Domain (centers j)).symm (NonlinearChartMeasure.point o.rightChart y)) k) at hk
  rw [right_point G c o hy] at hk
  exact congrArg (fun Z : MatrixFiber rank => (fderiv ℝ o.rightChart y (EuclideanSpace.single a 1)) k • Z) hk

theorem affine_ae (A : Connection G c) : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    left G c o A y a=
      -(fderiv ℝ (transition G c o) y (EuclideanSpace.single a 1)*MatrixFiber.transpose (transition G c o y))+
        transition G c o y*right G c o A y a*MatrixFiber.transpose (transition G c o y) := by
  filter_upwards [left_value_ae G c o A,right_value_ae G c o A,ae_restrict_mem o.open_patch.measurableSet]
    with y hl hr hy
  intro a
  rw [hl a,hr a]
  have he := BundleFiniteCurvatureConnection.form_affine G d j i
    (BundleFiniteCurvatureConnection.coefficient G d A) o.center (source_subset G c o hy)
      (frame o.center ((chartAt Domain o.center).symm y) a)
  have hp := PrincipalReferenceOneForm.pure_coordinates d j i o.center (source_subset G c o hy) a
  rw [hp] at he
  exact he


omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem transition_orthogonal {y : Domain} (hy : y∈o.U) :
    transition G c o y*MatrixFiber.transpose (transition G c o y)=1 :=
  G.orthogonal _ (transition_group G c o hy)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem left_jacobian_ae (A : Connection G c) : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    left G c o A y a=∑ k : Fin 4,(fderiv ℝ o.leftChart y (EuclideanSpace.single a 1)) k •
      physical G c i A (NonlinearChartMeasure.point o.leftChart y) k := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.leftWindow
    (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (physical G c i A)] with y hp
  intro a
  exact congrArg (fun z : CoefficientFiber rank => z a) hp

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem right_jacobian_ae (A : Connection G c) : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    right G c o A y a=∑ k : Fin 4,(fderiv ℝ o.rightChart y (EuclideanSpace.single a 1)) k •
      physical G c j A (NonlinearChartMeasure.point o.rightChart y) k := by
  filter_upwards [NonlinearChartDifferential.pullL_ae o.rightWindow
    (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (physical G c j A)] with y hp
  intro a
  exact congrArg (fun z : CoefficientFiber rank => z a) hp

variable {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hL : o.leftChart '' o.U⊆ball bL rL) (hR : o.rightChart '' o.U⊆ball bR rR)

theorem left_ball_eq (A : Connection G c) :
    NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono hL le_rfl) 2 (by norm_num)
      (GeometricPhysicalBallData.connection G c i hBL ((setting G c).coefficient A))=left G c o A := by
  apply Lp.ext
  filter_upwards [NonlinearChartDifferential.pullL_ae o.leftWindow
    (Measure.restrict_mono hL le_rfl) 2 (by norm_num)
      (GeometricPhysicalBallData.connection G c i hBL ((setting G c).coefficient A)),
    NonlinearChartDifferential.pullL_ae o.leftWindow
      (Measure.restrict_mono o.left_image le_rfl) 2 (by norm_num) (physical G c i A),
    (NonlinearChartRestriction.quasiFrom o.leftWindow (Measure.restrict_mono hL le_rfl)).ae
      (GeometricPhysicalBallData.connection_ae G c i hBL ((setting G c).coefficient A))] with y hb hp he
  exact hb.trans ((congrArg (NonlinearChartDifferential.action (fderiv ℝ o.leftChart y)) he).trans hp.symm)

theorem right_ball_eq (A : Connection G c) :
    NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono hR le_rfl) 2 (by norm_num)
      (GeometricPhysicalBallData.connection G c j hBR ((setting G c).coefficient A))=right G c o A := by
  apply Lp.ext
  filter_upwards [NonlinearChartDifferential.pullL_ae o.rightWindow
    (Measure.restrict_mono hR le_rfl) 2 (by norm_num)
      (GeometricPhysicalBallData.connection G c j hBR ((setting G c).coefficient A)),
    NonlinearChartDifferential.pullL_ae o.rightWindow
      (Measure.restrict_mono o.right_image le_rfl) 2 (by norm_num) (physical G c j A),
    (NonlinearChartRestriction.quasiFrom o.rightWindow (Measure.restrict_mono hR le_rfl)).ae
      (GeometricPhysicalBallData.connection_ae G c j hBR ((setting G c).coefficient A))] with y hb hp he
  exact hb.trans ((congrArg (NonlinearChartDifferential.action (fderiv ℝ o.rightChart y)) he).trans hp.symm)

variable {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀L : DiscreteRelativeGenerator.Node G bL rL} {P₀R : DiscreteRelativeGenerator.Node G bR rR}
  (U : GeometricBallTemporalCoulomb.Output G c i hBL u hT P₀L)
  (V : GeometricBallTemporalCoulomb.Output G c j hBR u hT P₀R)

theorem left_node_eq {t : ℝ} (ht : t∈Icc 0 T) :
    NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono hL le_rfl) 2 (by norm_num)
      (GeometricTemporalBallFields.nodeAt G c i hBL u U t).physical=left G c o (u.connection t) :=
  (congrArg (NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono hL le_rfl) 2 (by norm_num))
    (GeometricTemporalBallFields.physical_at G c i hBL u U ht)).trans (left_ball_eq G c o hBL hL (u.connection t))

theorem right_node_eq {t : ℝ} (ht : t∈Icc 0 T) :
    NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono hR le_rfl) 2 (by norm_num)
      (GeometricTemporalBallFields.nodeAt G c j hBR u V t).physical=right G c o (u.connection t) :=
  (congrArg (NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono hR le_rfl) 2 (by norm_num))
    (GeometricTemporalBallFields.physical_at G c j hBR u V ht)).trans (right_ball_eq G c o hBR hR (u.connection t))

theorem node_physical_affine_ae {t : ℝ} (ht : t∈Icc 0 T) : ∀ᵐ y ∂domainMeasure o.U,∀ a : Fin 4,
    (NonlinearChartDifferential.pullL o.leftWindow (Measure.restrict_mono hL le_rfl) 2 (by norm_num)
      (GeometricTemporalBallFields.nodeAt G c i hBL u U t).physical) y a=
      -(fderiv ℝ (transition G c o) y (EuclideanSpace.single a 1)*MatrixFiber.transpose (transition G c o y))+
        transition G c o y*
          (NonlinearChartDifferential.pullL o.rightWindow (Measure.restrict_mono hR le_rfl) 2 (by norm_num)
            (GeometricTemporalBallFields.nodeAt G c j hBR u V t).physical) y a*
              MatrixFiber.transpose (transition G c o y) := by
  filter_upwards [affine_ae G c o (u.connection t)] with y hy
  intro a
  have hl := congrArg (fun X : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) => X y a)
    (left_node_eq G c o hBL hL u U ht)
  have hr := congrArg (fun X : Lp (CoefficientFiber rank) 2 (domainMeasure o.U) => X y a)
    (right_node_eq G c o hBR hR u V ht)
  exact hl.trans ((hy a).trans (congrArg (fun Z : MatrixFiber rank =>
    -(fderiv ℝ (transition G c o) y (EuclideanSpace.single a 1)*MatrixFiber.transpose (transition G c o y))+
      transition G c o y*Z*MatrixFiber.transpose (transition G c o y)) hr.symm))

end
end YangMillsUniqueness.Geometry.GeometricPhysicalConnectionOverlap
