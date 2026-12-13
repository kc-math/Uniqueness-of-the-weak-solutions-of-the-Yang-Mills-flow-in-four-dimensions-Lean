import YangMillsUniqueness.Geometry.GeometricOpenCovariantCurvatureOverlap
import YangMillsUniqueness.Geometry.GeometricRelativeDerivativeNativeTransport
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureChartCritical

/-! Actual TWO-flow relative covariant curvature derivative comparison on
an entire admitted open principal overlap, with both connection differences
and the actual endpoint/second-flow derivative term retained. -/
namespace YangMillsUniqueness.Geometry.GeometricOpenRelativeCurvatureOverlap
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section GraphDifference
variable {rank : ℕ} {W : Set Domain}

def difference (F H : OpenCriticalWeakCovariantTransfer.Graph rank W) :
    OpenCriticalWeakCovariantTransfer.Graph rank W where
  value := F.value-H.value
  four := F.four-H.four
  four_ae := by
    filter_upwards [Lp.coeFn_sub F.four H.four,Lp.coeFn_sub F.value H.value,F.four_ae,H.four_ae]
      with x hf hv hF hH
    simp only [Pi.sub_apply] at hf hv
    rw [hf,hv,hF,hH]
  gradient := F.gradient-H.gradient
  weak_gradient := WeakCoulombSubtraction.weakGradient_lp_sub _ _ _ _ F.weak_gradient H.weak_gradient

theorem covariant_difference_eq (A B : Lp (CoefficientFiber rank) 4 (domainMeasure W))
    (F H : OpenCriticalWeakCovariantTransfer.Graph rank W) :
    OpenCriticalWeakCovariantTransfer.covariant A F-OpenCriticalWeakCovariantTransfer.covariant B H=
      OpenCriticalWeakCovariantTransfer.covariant A (difference F H)+
        WeakNeumannSolver.bracketL (domainMeasure W) (A-B) H.four := by
  simp only [OpenCriticalWeakCovariantTransfer.covariant,difference,map_sub,sub_apply]
  abel

theorem has_covariantGradient (A : Lp (CoefficientFiber rank) 4 (domainMeasure W))
    (F : OpenCriticalWeakCovariantTransfer.Graph rank W) :
    WeakCovariantGauge.HasCovariantGradient W A F.value (OpenCriticalWeakCovariantTransfer.covariant A F) := by
  apply SmoothWeakGradient.weakGradient_congr F.weak_gradient (EventuallyEq.refl _ _)
  filter_upwards [OpenCriticalWeakCovariantTransfer.covariant_ae A F] with x hx
  apply PiLp.ext
  intro k
  change F.gradient x k=OpenCriticalWeakCovariantTransfer.covariant A F x k-⁅A x k,F.value x⁆
  rw [hx k,add_sub_cancel_right]
end GraphDifference

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hwL : o.leftWindow.image⊆ball bL rL) (hwR : o.rightWindow.image⊆ball bR rR)
  {T : ℝ} {z : Initial G c} (u : Fin 2 → Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : ∀ k,GeometricBallTemporalCoulomb.Output G c i hBL (u k) hT PL)
  (V : ∀ k,GeometricBallTemporalCoulomb.Output G c j hBR (u k) hT PR)
  (hpositiveL : ∀ k,∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL (u k) t))
  (hpositiveR : ∀ k,∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
      (GeometricPhysicalBallPath.connectionPath G c j hBR (u k) t))
  (hrL : 0<rL) (hrR : 0<rR)
local notation "μ" => domainMeasure o.U
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local notation "sL" => GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o
local notation "sR" => GeometricOpenCovariantCurvatureOverlap.rightSmooth G c o
local instance finite_overlap : IsFiniteMeasure μ := o.leftWindow.source_finite

def leftGraph (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : OpenCriticalWeakCovariantTransfer.Graph rank o.U :=
  GeometricOpenCovariantCurvatureOverlap.leftGraph G c o hBL hwL (u k) (U k) (hpositiveL k) hrL t a b

def rightGraph (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : OpenCriticalWeakCovariantTransfer.Graph rank o.U :=
  GeometricOpenCovariantCurvatureOverlap.rightGraph G c o hBR hwR (u k) (V k) (hpositiveR k) hrR t a b
local notation "GL" => leftGraph G c o hBL hwL u U hpositiveL hrL
local notation "GR" => rightGraph G c o hBR hwR u V hpositiveR hrR

def leftConnection (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  GeometricOpenSpatialOverlapGauge.leftConnectionFour G c o hBL hwL (u k) (U k) t

def rightConnection (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  GeometricOpenSpatialOverlapGauge.rightConnectionFour G c o hBR hwR (u k) (V k) t
local notation "AL" => leftConnection G c o hBL hwL u U
local notation "AR" => rightConnection G c o hBR hwR u V

def leftCovariant (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  GeometricOpenCovariantCurvatureOverlap.leftCovariant G c o hBL hwL (u k) (U k) (hpositiveL k) hrL t a b

def rightCovariant (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  GeometricOpenCovariantCurvatureOverlap.rightCovariant G c o hBR hwR (u k) (V k) (hpositiveR k) hrR t a b
local notation "CL" => leftCovariant G c o hBL hwL u U hpositiveL hrL
local notation "CR" => rightCovariant G c o hBR hwR u V hpositiveR hrR

def leftRelative (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  OpenCriticalWeakCovariantTransfer.covariant (AL 0 t) (difference (GL 0 t a b) (GL 1 t a b))

def rightRelative (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  OpenCriticalWeakCovariantTransfer.covariant (AR 0 t) (difference (GR 0 t a b) (GR 1 t a b))

def leftCritical (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (MatrixFiber rank) 4 μ := (GL 1 t a b).four

def rightCritical (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (MatrixFiber rank) 4 μ := (GR 1 t a b).four
local notation "RL" => leftRelative G c o hBL hwL u U hpositiveL hrL
local notation "RR" => rightRelative G c o hBR hwR u V hpositiveR hrR
local notation "FL" => leftCritical G c o hBL hwL u U hpositiveL hrL
local notation "FR" => rightCritical G c o hBR hwR u V hpositiveR hrR

theorem left_relative_covariantGradient (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient o.U (AL 0 t)
      (difference (GL 0 t a b) (GL 1 t a b)).value (RL t a b) :=
  has_covariantGradient (AL 0 t) (difference (GL 0 t a b) (GL 1 t a b))

theorem right_relative_covariantGradient (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient o.U (AR 0 t)
      (difference (GR 0 t a b) (GR 1 t a b)).value (RR t a b) :=
  has_covariantGradient (AR 0 t) (difference (GR 0 t a b) (GR 1 t a b))

theorem left_difference_eq (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    CL 0 t a b-CL 1 t a b=RL t a b+WeakNeumannSolver.bracketL μ (AL 0 t-AL 1 t) (FL t a b) :=
  covariant_difference_eq (AL 0 t) (AL 1 t) (GL 0 t a b) (GL 1 t a b)

theorem right_difference_eq (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    CR 0 t a b-CR 1 t a b=RR t a b+WeakNeumannSolver.bracketL μ (AR 0 t-AR 1 t) (FR t a b) :=
  covariant_difference_eq (AR 0 t) (AR 1 t) (GR 0 t a b) (GR 1 t a b)

def overlapClass (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 2 μ :=
  GeometricCurvatureOverlapEnergy.overlapClass G c o hBL hBR hwL hwR u U V k t

def endpoint (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 4 μ :=
  GeometricCurvatureOverlapEnergy.endpoint G c o hBL hBR hwL hwR u U V t
local notation "Q" => overlapClass G c o hBL hBR hwL hwR u U V
local notation "H" => endpoint G c o hBL hBR hwL hwR u U V

theorem overlapClass_orthogonal (k : Fin 2) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂μ,Q k t x*MatrixFiber.transpose (Q k t x)=1 :=
  GeometricCurvatureOverlapEnergy.overlapClass_orthogonal G c o hBL hBR hwL hwR u U V k t

theorem endpoint_negative_ae (t : Icc (0 : ℝ) T) : -H t =ᵐ[μ] fun x => Q 1 t x-Q 0 t x :=
  GeometricCurvatureOverlapEnergy.endpoint_negative_ae G c o hBL hBR hwL hwR u U V t

theorem covariant_conjugate (k : Fin 2) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    CR k t a b=FixedOrthogonalConjugation.coefficient (Q k t)
      (overlapClass_orthogonal G c o hBL hBR hwL hwR u U V k t) (CL k t a b) := by
  let S := GeometricOpenSpatialOverlapGauge.criticalField G c o hBL hBR hwL hwR (u k) (U k) (V k) hrL hrR t
  have hQ : OpenCriticalWeakCovariantTransfer.valueTwo S=Q k t := by
    apply Lp.ext
    filter_upwards [OpenCriticalWeakCovariantTransfer.valueTwo_ae S,
      GeometricOpenSpatialOverlapGauge.critical_value_ae G c o hBL hBR hwL hwR (u k) (U k) (V k) hrL hrR t,
      GeometricCurvatureOverlapEnergy.overlapClass_geometric_ae G c o hBL hBR hwL hwR u U V k t]
      with x h2 hs hq
    exact h2.trans (hs.trans hq.symm)
  have he := GeometricOpenCovariantCurvatureOverlap.covariant_eq G c o hBL hBR hwL hwR
    (u k) (U k) (V k) (hpositiveL k) (hpositiveR k) hrL hrR t ht a b
  change CR k t a b=FixedOrthogonalConjugation.coefficient (OpenCriticalWeakCovariantTransfer.valueTwo S) _ (CL k t a b) at he
  refine he.trans ?_
  apply Lp.ext
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae (OpenCriticalWeakCovariantTransfer.valueTwo S)
      (OpenCriticalWeakCovariantTransfer.orthogonalTwo S
        (GeometricOpenSpatialOverlapGauge.critical_orthogonal G c o hBL hBR hwL hwR (u k) (U k) (V k) hrL hrR t))
      (CL k t a b),
    FixedOrthogonalConjugation.coefficient_ae (Q k t)
      (overlapClass_orthogonal G c o hBL hBR hwL hwR u U V k t) (CL k t a b)] with x hp hq
  exact hp.trans ((congrArg (fun Z : MatrixFiber rank => GaugeForcing.action Z Z (CL k t a b x))
    (congrArg (fun Z : Lp (MatrixFiber rank) 2 μ => Z x) hQ)).trans hq.symm)

def secondDerivativeCritical (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b k : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  ConstructedHigherCurvatureChartCritical.critical (U 1) (hpositiveL 1) hrL wL sL hwL
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) a b k

theorem secondDerivativeCritical_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b k : Fin 4) :
    secondDerivativeCritical G c o hBL hwL u U hpositiveL hrL t ht a b k =ᵐ[μ]
      GeometricRelativeCovariantCurvatureOverlap.coefficientComponent k (CL 1 t a b) := by
  have hn := GeometricOpenCovariantCurvatureOverlap.leftCovariant_eq_native G c o hBL hwL (u 1) (U 1)
    (hpositiveL 1) hrL t a b
  filter_upwards [ConstructedHigherCurvatureChartCritical.critical_ae (U 1) (hpositiveL 1) hrL wL sL hwL
      (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) a b k,
    GeometricRelativeCovariantCurvatureOverlap.coefficientComponent_ae k (CL 1 t a b)] with x hc hp
  exact hc.trans ((congrArg (fun Z : Lp (CoefficientFiber rank) 2 μ => Z x k) hn).symm.trans hp.symm)

theorem relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ‖RR t a b‖^2≤4*‖RL t a b‖^2+
      16*‖H t‖^2*(∑ k : Fin 4,‖secondDerivativeCritical G c o hBL hwL u U hpositiveL hrL t ht a b k‖^2)+
      16*‖AL 0 t-AL 1 t‖^2*‖FL t a b‖^2+
      16*‖AR 0 t-AR 1 t‖^2*‖FR t a b‖^2 := by
  have he := GeometricRelativeCovariantCurvatureOverlap.norm_relative_sq_le (Q 0 t) (Q 1 t)
    (overlapClass_orthogonal G c o hBL hBR hwL hwR u U V 0 t)
    (overlapClass_orthogonal G c o hBL hBR hwL hwR u U V 1 t)
    (CL 0 t a b) (CL 1 t a b) (CR 0 t a b) (CR 1 t a b) (RL t a b) (RR t a b)
    (AL 0 t-AL 1 t) (AR 0 t-AR 1 t) (FL t a b) (FR t a b) (-H t)
    (secondDerivativeCritical G c o hBL hwL u U hpositiveL hrL t ht a b)
    (endpoint_negative_ae G c o hBL hBR hwL hwR u U V t)
    (secondDerivativeCritical_ae G c o hBL hwL u U hpositiveL hrL t ht a b)
    (covariant_conjugate G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR 0 t ht a b)
    (covariant_conjugate G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR 1 t ht a b)
    (left_difference_eq G c o hBL hwL u U hpositiveL hrL t a b)
    (right_difference_eq G c o hBR hwR u V hpositiveR hrR t a b)
  simpa only [norm_neg] using he

def leftRelativeEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖RL t a b‖^2

def rightRelativeEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖RR t a b‖^2

def secondDerivativeCriticalEnergy (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ℝ :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ k : Fin 4,
    ‖secondDerivativeCritical G c o hBL hwL u U hpositiveL hrL t ht a b k‖^2

def secondLeftCriticalEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖FL t a b‖^2

def secondRightCriticalEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖FR t a b‖^2

theorem total_relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    rightRelativeEnergy G c o hBR hwR u V hpositiveR hrR t≤
      4*leftRelativeEnergy G c o hBL hwL u U hpositiveL hrL t+
      16*‖H t‖^2*secondDerivativeCriticalEnergy G c o hBL hwL u U hpositiveL hrL t ht+
      16*‖AL 0 t-AL 1 t‖^2*secondLeftCriticalEnergy G c o hBL hwL u U hpositiveL hrL t+
      16*‖AR 0 t-AR 1 t‖^2*secondRightCriticalEnergy G c o hBR hwR u V hpositiveR hrR t := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
      relative_energy_le G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR t ht a b))
  simpa only [leftRelativeEnergy,rightRelativeEnergy,secondDerivativeCriticalEnergy,
    secondLeftCriticalEnergy,secondRightCriticalEnergy,Finset.sum_add_distrib,←Finset.mul_sum] using hs


theorem left_value_eq (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    SmoothChartTwoFormH1.values wL sL hwL 2 (by norm_num)
      (GeometricRelativeDerivativeNativeTransport.nativeValue (U 0) (U 1) t) a b=
      (difference (GL 0 t a b) (GL 1 t a b)).value :=
  GeometricRelativeDerivativeNativeTransport.values_sub wL sL hwL
    (ConstructedCompactCurvatureHodge.values (U 0) t) (ConstructedCompactCurvatureHodge.values (U 1) t) a b

theorem right_value_eq (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    SmoothChartTwoFormH1.values wR sR hwR 2 (by norm_num)
      (GeometricRelativeDerivativeNativeTransport.nativeValue (V 0) (V 1) t) a b=
      (difference (GR 0 t a b) (GR 1 t a b)).value :=
  GeometricRelativeDerivativeNativeTransport.values_sub wR sR hwR
    (ConstructedCompactCurvatureHodge.values (V 0) t) (ConstructedCompactCurvatureHodge.values (V 1) t) a b

theorem left_eq_native_transport (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    RL t a b=GeometricRelativeDerivativeNativeTransport.transport (U 0) (U 1)
      (hpositiveL 0) (hpositiveL 1) hrL wL sL hwL t a b := by
  have hc := GeometricRelativeDerivativeNativeTransport.transport_covariant (U 0) (U 1)
    (hpositiveL 0) (hpositiveL 1) hrL wL sL hwL t a b
  have hA : ConstructedCurvatureChartCovariant.connectionFour (U 0) wL hwL t=AL 0 t := by
    change ConstructedGaugeChartSobolev.connectionFour o.leftWindow hwL (U 0) (projIcc 0 T hT.le t)=_
    rw [projIcc_of_mem hT.le t.property]
    rfl
  have ha : ConstructedCurvatureChartCovariant.connectionFour (U 0) wL hwL t =ᵐ[μ] AL 0 t :=
    Eventually.of_forall (fun x => congrArg (fun A : Lp (CoefficientFiber rank) 4 μ => A x) hA)
  have hf : SmoothChartTwoFormH1.values wL sL hwL 2 (by norm_num)
      (GeometricRelativeDerivativeNativeTransport.nativeValue (U 0) (U 1) t) a b =ᵐ[μ]
      (difference (GL 0 t a b) (GL 1 t a b)).value :=
    Eventually.of_forall (fun x => congrArg (fun F : Lp (MatrixFiber rank) 2 μ => F x)
      (left_value_eq G c o hBL hwL u U hpositiveL hrL t a b))
  exact GeometricRelativeDerivativeNativeTransport.covariant_unique o.open_patch (AL 0 t) _ _ _
    (left_relative_covariantGradient G c o hBL hwL u U hpositiveL hrL t a b)
    (hc.congr ha hf (EventuallyEq.refl _ _))

theorem right_eq_native_transport (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    RR t a b=GeometricRelativeDerivativeNativeTransport.transport (V 0) (V 1)
      (hpositiveR 0) (hpositiveR 1) hrR wR sR hwR t a b := by
  have hc := GeometricRelativeDerivativeNativeTransport.transport_covariant (V 0) (V 1)
    (hpositiveR 0) (hpositiveR 1) hrR wR sR hwR t a b
  have hA : ConstructedCurvatureChartCovariant.connectionFour (V 0) wR hwR t=AR 0 t := by
    change ConstructedGaugeChartSobolev.connectionFour o.rightWindow hwR (V 0) (projIcc 0 T hT.le t)=_
    rw [projIcc_of_mem hT.le t.property]
    rfl
  have ha : ConstructedCurvatureChartCovariant.connectionFour (V 0) wR hwR t =ᵐ[μ] AR 0 t :=
    Eventually.of_forall (fun x => congrArg (fun A : Lp (CoefficientFiber rank) 4 μ => A x) hA)
  have hf : SmoothChartTwoFormH1.values wR sR hwR 2 (by norm_num)
      (GeometricRelativeDerivativeNativeTransport.nativeValue (V 0) (V 1) t) a b =ᵐ[μ]
      (difference (GR 0 t a b) (GR 1 t a b)).value :=
    Eventually.of_forall (fun x => congrArg (fun F : Lp (MatrixFiber rank) 2 μ => F x)
      (right_value_eq G c o hBR hwR u V hpositiveR hrR t a b))
  exact GeometricRelativeDerivativeNativeTransport.covariant_unique o.open_patch (AR 0 t) _ _ _
    (right_relative_covariantGradient G c o hBR hwR u V hpositiveR hrR t a b)
    (hc.congr ha hf (EventuallyEq.refl _ _))

theorem norm_left_le_native (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    ‖RL t a b‖≤∑ z : Fin 4×Fin 4,∑ k : Fin 4,
      (GeometricRelativeDerivativeNativeTransport.valueCoefficient (rank := rank) wL a b z.1 z.2 k*
        ‖ConstructedCovariantCurvatureDifference.value (U 0) (U 1) z.1 z.2 t‖+
      GeometricRelativeDerivativeNativeTransport.relativeCoefficient (rank := rank) wL a b z.1 z.2*
        ‖ConstructedCovariantCurvatureDifference.relative (U 0) (U 1) (hpositiveL 0) (hpositiveL 1) hrL z.1 z.2 t‖) :=
  (le_of_eq (congrArg norm (left_eq_native_transport G c o hBL hwL u U hpositiveL hrL t a b))).trans
    (GeometricRelativeDerivativeNativeTransport.norm_transport_le wL sL hwL
      (GeometricRelativeDerivativeNativeTransport.nativeValue (U 0) (U 1) t)
      (GeometricRelativeDerivativeNativeTransport.nativeRelative (U 0) (U 1) (hpositiveL 0) (hpositiveL 1) hrL t) a b)

theorem norm_right_le_native (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    ‖RR t a b‖≤∑ z : Fin 4×Fin 4,∑ k : Fin 4,
      (GeometricRelativeDerivativeNativeTransport.valueCoefficient (rank := rank) wR a b z.1 z.2 k*
        ‖ConstructedCovariantCurvatureDifference.value (V 0) (V 1) z.1 z.2 t‖+
      GeometricRelativeDerivativeNativeTransport.relativeCoefficient (rank := rank) wR a b z.1 z.2*
        ‖ConstructedCovariantCurvatureDifference.relative (V 0) (V 1) (hpositiveR 0) (hpositiveR 1) hrR z.1 z.2 t‖) :=
  (le_of_eq (congrArg norm (right_eq_native_transport G c o hBR hwR u V hpositiveR hrR t a b))).trans
    (GeometricRelativeDerivativeNativeTransport.norm_transport_le wR sR hwR
      (GeometricRelativeDerivativeNativeTransport.nativeValue (V 0) (V 1) t)
      (GeometricRelativeDerivativeNativeTransport.nativeRelative (V 0) (V 1) (hpositiveR 0) (hpositiveR 1) hrR t) a b)

end
end YangMillsUniqueness.Geometry.GeometricOpenRelativeCurvatureOverlap
