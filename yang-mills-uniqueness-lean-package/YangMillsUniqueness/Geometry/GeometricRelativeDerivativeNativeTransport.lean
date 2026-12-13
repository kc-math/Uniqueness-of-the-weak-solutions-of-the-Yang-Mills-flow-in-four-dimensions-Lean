import YangMillsUniqueness.Geometry.GeometricRelativeCovariantCurvatureOverlap
import YangMillsUniqueness.Analysis.ConstructedCovariantCurvatureDifference
import YangMillsUniqueness.Spatial.CompactScalarGradient

/-! Exact transport of the EXISTING native relative covariant curvature
derivative, including both Hessian times curvature-difference terms. -/
namespace YangMillsUniqueness.Geometry.GeometricRelativeDerivativeNativeTransport
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open C2ChartCoefficients SmoothChartTwoFormCoefficients
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (x : Domain) (s : ℝ) : IsFiniteMeasure (domainMeasure (ball x s)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

section Uniqueness
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
theorem covariant_unique (hU : IsOpen U) (a : Domain → CoefficientFiber rank)
    (f : Domain → MatrixFiber rank) (C D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hC : WeakCovariantGauge.HasCovariantGradient U a f C)
    (hD : WeakCovariantGauge.HasCovariantGradient U a f D) : C=D := by
  have hz : WeakGradient U (0 : Lp (MatrixFiber rank) 2 (domainMeasure U))
      (C-D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) := by
    apply SmoothWeakGradient.weakGradient_congr (WeakCoulombSubtraction.weakGradient_sub hC hD)
    · filter_upwards [Lp.coeFn_zero (MatrixFiber rank) 2 (domainMeasure U)] with x hx
      simpa only [Pi.sub_apply,Pi.zero_apply,sub_self] using hx.symm
    · filter_upwards [Lp.coeFn_sub C D] with x hx
      change (C x-WeakNeumannSolver.coefficientBracket (a x) (f x))-
        (D x-WeakNeumannSolver.coefficientBracket (a x) (f x))=(C-D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) x
      have hc : (C x-WeakNeumannSolver.coefficientBracket (a x) (f x))-
          (D x-WeakNeumannSolver.coefficientBracket (a x) (f x))=C x-D x := by abel
      exact hc.trans hx.symm
  have hzero : WeakGradient U (0 : Lp (MatrixFiber rank) 2 (domainMeasure U))
      (0 : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :=
    (WeakSobolevClosed.mem_weakGraph_iff U (0 : WeakSobolevClosed.Ambient (rank := rank) U)).mp
      (WeakSobolevClosed.weakGraph U).zero_mem
  exact sub_eq_zero.mp (LocalWeakGradientUniqueness.weakGradient_unique hU _ _ _ hz hzero)
end Uniqueness

theorem action_covariant {rank : ℕ} (L : Domain →L[ℝ] Domain)
    (a D : CoefficientFiber rank) (q : MatrixFiber rank) :
    NonlinearChartDifferential.action L (D+WeakNeumannSolver.coefficientBracket a q)=
      NonlinearChartDifferential.action L D+
        WeakNeumannSolver.coefficientBracket (NonlinearChartDifferential.action L a) q := by
  apply PiLp.ext
  intro k
  simp only [NonlinearChartDifferential.action_apply,PiLp.add_apply,
    WeakNeumannSolver.coefficientBracket_apply,smul_add,Finset.sum_add_distrib,
    Ring.lie_def,smul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm]

section Chart
variable {rank : ℕ} (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  {b : Domain} {r : ℝ} (hw : w.toWindow.image⊆ball b r)
local notation "μ" => domainMeasure (ball b r)

def pulledConnection (a : Domain → CoefficientFiber rank) (x : Domain) : CoefficientFiber rank :=
  NonlinearChartDifferential.action (fderiv ℝ w.chart x) (a (NonlinearChartMeasure.point w.chart x))

theorem pull_relation (a : Domain → CoefficientFiber rank) (q : Lp (MatrixFiber rank) 2 μ)
    (D C : Lp (CoefficientFiber rank) 2 μ)
    (hC : C =ᵐ[μ] fun x => D x+WeakNeumannSolver.coefficientBracket (a x) (q x)) :
    NonlinearChartSobolev.gradientL w.toWindow hw C =ᵐ[w.sourceMeasure] fun x =>
      NonlinearChartSobolev.gradientL w.toWindow hw D x+
        WeakNeumannSolver.coefficientBracket (pulledConnection w a x)
          (NonlinearChartSobolev.valueL w.toWindow hw q x) := by
  filter_upwards [NonlinearChartSobolev.gradientL_ae w.toWindow hw C,
    NonlinearChartSobolev.gradientL_ae w.toWindow hw D,
    NonlinearChartSobolev.valueL_ae w.toWindow hw q,
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae hC]
    with x hc hd hq hsrc
  rw [hc,hd,hq,hsrc]
  exact action_covariant _ _ _ _

theorem values_sub (F H : SmoothChartTwoFormH1.Fields rank 2 (ball b r)) (i k : Fin 4) :
    SmoothChartTwoFormH1.values w hSmooth hw 2 (by norm_num) (fun a c => F a c-H a c) i k=
      SmoothChartTwoFormH1.values w hSmooth hw 2 (by norm_num) F i k-
        SmoothChartTwoFormH1.values w hSmooth hw 2 (by norm_num) H i k := by
  simp only [SmoothChartTwoFormH1.values,map_sub,Finset.sum_sub_distrib]

theorem transport_covariantGradient (hr : 0<r) (a : Domain → CoefficientFiber rank)
    (F : SmoothChartTwoFormH1.Fields rank 2 (ball b r))
    (D C : SmoothChartTwoFormH1.Gradients rank (ball b r))
    (hD : ∀ i k,WeakGradient (ball b r) (F i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[μ] fun x => D i k x+
      WeakNeumannSolver.coefficientBracket (a x) (F i k x)) (i k : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient w.U (pulledConnection w a)
      (SmoothChartTwoFormH1.values w hSmooth hw 2 (by norm_num) F i k)
      (SmoothChartTwoFormH1.derivatives w hSmooth hw F C i k) := by
  exact CompactScalarGradient.sum_covariant w.toWindow Finset.univ (pulledConnection w a)
    (fun z : Fin 4×Fin 4 => SmoothChartTwoFormH1.component w hSmooth hw 2 (by norm_num) i k z.1 z.2 (F z.1 z.2))
    (fun z : Fin 4×Fin 4 => SmoothChartTwoFormH1.derivativeTerm w hSmooth hw F C i k z.1 z.2)
    (fun z _ => CompactScalarGradient.covariant_gradient w.toWindow (coefficient w i k z.1 z.2)
      (coefficient_smooth w hSmooth i k z.1 z.2) (pulledConnection w a)
      (NonlinearChartSobolev.valueL w.toWindow hw (F z.1 z.2))
      (NonlinearChartSobolev.gradientL w.toWindow hw (D z.1 z.2))
      (NonlinearChartSobolev.gradientL w.toWindow hw (C z.1 z.2))
      (NonlinearChartSobolev.weakGradient_pull w.toWindow hw hr _ _ (hD z.1 z.2))
      (pull_relation w hw a _ _ _ (hC z.1 z.2)))

theorem norm_project_le (k : Fin 4) (C : Lp (CoefficientFiber rank) 2 w.sourceMeasure) :
    ‖CompactScalarGradient.project w.toWindow k C‖≤‖C‖ := by
  have hp : ‖PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k‖≤1 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      (fun v => by simpa only [PiLp.proj_apply,one_mul] using PiLp.norm_apply_le v k)
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k).norm_compLp_le C).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg C))

def valueCoefficient (i k a c j : Fin 4) : ℝ :=
  CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow
    (fun x => testDerivative (coefficient w i k a c) x j)*NonlinearChartLp.pullBound w.toWindow 2
def relativeCoefficient (i k a c : Fin 4) : ℝ :=
  CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow (coefficient w i k a c)*
    (NonlinearChartDifferential.bound rank w.toWindow*NonlinearChartLp.pullBound w.toWindow 2)

theorem norm_transport_le (F : SmoothChartTwoFormH1.Fields rank 2 (ball b r))
    (C : SmoothChartTwoFormH1.Gradients rank (ball b r)) (i k : Fin 4) :
    ‖SmoothChartTwoFormH1.derivatives w hSmooth hw F C i k‖≤∑ z : Fin 4×Fin 4,∑ j : Fin 4,
      (valueCoefficient (rank := rank) w i k z.1 z.2 j*‖F z.1 z.2‖+
        relativeCoefficient (rank := rank) w i k z.1 z.2*‖C z.1 z.2‖) := by
  apply (SmoothChartTwoFormH1.norm_derivatives_le w hSmooth hw F C i k).trans
  apply Finset.sum_le_sum
  intro z _
  apply Finset.sum_le_sum
  intro j _
  have hq := mul_le_mul_of_nonneg_left (NonlinearChartSobolev.norm_valueL_le w.toWindow hw (F z.1 z.2))
    (CompactScalarGradient.bound_nonneg (V := MatrixFiber rank) w.toWindow
      (fun x => testDerivative (coefficient w i k z.1 z.2) x j))
  have hC := (norm_project_le w j (NonlinearChartSobolev.gradientL w.toWindow hw (C z.1 z.2))).trans
    (NonlinearChartSobolev.norm_gradientL_le w.toWindow hw (C z.1 z.2))
  have hc := mul_le_mul_of_nonneg_left hC
    (CompactScalarGradient.bound_nonneg (V := MatrixFiber rank) w.toWindow (coefficient w i k z.1 z.2))
  exact (add_le_add hq hc).trans_eq (by dsimp only [valueCoefficient,relativeCoefficient];ring)
end Chart

section NativeOutputs
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (P : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (hO : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hP : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (B t))
  (hr : 0<r) (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hw : w.toWindow.image⊆ball b r)

def nativeValue (t : ℝ) : SmoothChartTwoFormH1.Fields rank 2 (ball b r) :=
  fun a c => ConstructedCovariantCurvatureDifference.value O P a c t
def nativeRelative (t : ℝ) : SmoothChartTwoFormH1.Gradients rank (ball b r) :=
  fun a c => ConstructedCovariantCurvatureDifference.relative O P hO hP hr a c t
def transport (t : ℝ) (i k : Fin 4) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  SmoothChartTwoFormH1.derivatives w hSmooth hw (nativeValue O P t) (nativeRelative O P hO hP hr t) i k

theorem source_connection_ae (t : ℝ) :
    ConstructedCurvatureChartCovariant.connectionFour O w hw t =ᵐ[w.sourceMeasure]
      pulledConnection w ((O.node (projIcc 0 T hT.le t)).connection.four) :=
  NonlinearChartDifferential.pullL_ae w.toWindow (ConstructedGaugeChart.image_measure_le w.toWindow hw)
    4 (by norm_num) (O.node (projIcc 0 T hT.le t)).connection.four

theorem transport_covariant (t : ℝ) (i k : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient w.U
      (ConstructedCurvatureChartCovariant.connectionFour O w hw t)
      (SmoothChartTwoFormH1.values w hSmooth hw 2 (by norm_num) (nativeValue O P t) i k)
      (transport O P hO hP hr w hSmooth hw t i k) := by
  have hc := transport_covariantGradient w hSmooth hw hr
    (O.node (projIcc 0 T hT.le t)).connection.four (nativeValue O P t)
    (fun a c => ConstructedCovariantCurvatureDifference.ordinary O P hO hP hr a c t)
    (nativeRelative O P hO hP hr t)
    (fun a c => ConstructedCovariantCurvatureDifference.ordinary_weak O P hO hP hr a c t)
    (fun a c => ConstructedCovariantCurvatureDifference.relative_ae O P hO hP hr a c t) i k
  exact hc.congr (source_connection_ae O w hw t).symm (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)

theorem transport_explicit (t : ℝ) (i k : Fin 4) :
    transport O P hO hP hr w hSmooth hw t i k =ᵐ[w.sourceMeasure] fun x => WithLp.toLp 2 (fun j : Fin 4 =>
      ∑ z : Fin 4×Fin 4,
        ((hessian w x i j z.1*jacobian w x k z.2+jacobian w x i z.1*hessian w x k j z.2) •
          ConstructedCovariantCurvatureDifference.value O P z.1 z.2 t (NonlinearChartMeasure.point w.chart x)+
        ∑ a : Fin 4,(jacobian w x i z.1*jacobian w x k z.2*jacobian w x j a) •
          ConstructedCovariantCurvatureDifference.relative O P hO hP hr z.1 z.2 t
            (NonlinearChartMeasure.point w.chart x) a)) :=
  SmoothChartTwoFormCompatibility.derivatives_explicit w hSmooth hw _ _ i k
end NativeOutputs

section ActualFlows
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  (y : Domain) {bL bR : Domain} {rL rR : ℝ}
  (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
local notation "e" => BundleOverlapBallRefinement.window o y bL bR rL rR d
local notation "wL" => BundleOverlapWeakH1.leftWindow2 e
local notation "wR" => BundleOverlapWeakH1.rightWindow2 e
local notation "hL" => BundleOverlapBallRefinement.left_image o y bL bR rL rR d
local notation "hR" => BundleOverlapBallRefinement.right_image o y bL bR rL rR d
local notation "sL" => GeometricCovariantCurvatureOverlap.leftSmooth G c o y d
local notation "sR" => GeometricCovariantCurvatureOverlap.rightSmooth G c o y d
local notation "μ" => domainMeasure (ball y d.radius)
variable
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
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
local notation "GL" => GeometricRelativeCovariantCurvatureOverlap.leftGraph G c o y d hBL u U hpositiveL hrL
local notation "GR" => GeometricRelativeCovariantCurvatureOverlap.rightGraph G c o y d hBR u V hpositiveR hrR
local notation "AL" => GeometricRelativeCovariantCurvatureOverlap.leftConnection G c o y d hBL u U
local notation "AR" => GeometricRelativeCovariantCurvatureOverlap.rightConnection G c o y d hBR u V
local notation "RL" => GeometricRelativeCovariantCurvatureOverlap.leftRelative G c o y d hBL u U hpositiveL hrL
local notation "RR" => GeometricRelativeCovariantCurvatureOverlap.rightRelative G c o y d hBR u V hpositiveR hrR

theorem left_value_eq (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    SmoothChartTwoFormH1.values wL sL hL 2 (by norm_num) (nativeValue (U 0) (U 1) t) a b=
      SobolevTraceLinear.graphValue (GL 0 t a b-GL 1 t a b) := by
  have hv : SobolevTraceLinear.graphValue (GL 0 t a b-GL 1 t a b)=
      SobolevTraceLinear.graphValue (GL 0 t a b)-SobolevTraceLinear.graphValue (GL 1 t a b) := map_sub _ _ _
  exact (values_sub wL sL hL (ConstructedCompactCurvatureHodge.values (U 0) t)
    (ConstructedCompactCurvatureHodge.values (U 1) t) a b).trans hv.symm
theorem right_value_eq (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    SmoothChartTwoFormH1.values wR sR hR 2 (by norm_num) (nativeValue (V 0) (V 1) t) a b=
      SobolevTraceLinear.graphValue (GR 0 t a b-GR 1 t a b) := by
  have hv : SobolevTraceLinear.graphValue (GR 0 t a b-GR 1 t a b)=
      SobolevTraceLinear.graphValue (GR 0 t a b)-SobolevTraceLinear.graphValue (GR 1 t a b) := map_sub _ _ _
  exact (values_sub wR sR hR (ConstructedCompactCurvatureHodge.values (V 0) t)
    (ConstructedCompactCurvatureHodge.values (V 1) t) a b).trans hv.symm

theorem left_eq_native_transport (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    RL t a b=transport (U 0) (U 1) (hpositiveL 0) (hpositiveL 1) hrL wL sL hL t a b := by
  have hc := transport_covariant (U 0) (U 1) (hpositiveL 0) (hpositiveL 1) hrL wL sL hL t a b
  have hA : ConstructedCurvatureChartCovariant.connectionFour (U 0) wL hL t=AL 0 t := by
    change ConstructedGaugeChartSobolev.connectionFour (e).leftWindow hL (U 0) (projIcc 0 T hT.le t)=_
    rw [projIcc_of_mem hT.le t.property]
    rfl
  have ha : ConstructedCurvatureChartCovariant.connectionFour (U 0) wL hL t =ᵐ[μ] AL 0 t :=
    Eventually.of_forall (fun x => congrArg (fun A : Lp (CoefficientFiber rank) 4 μ => A x) hA)
  have hf : SmoothChartTwoFormH1.values wL sL hL 2 (by norm_num) (nativeValue (U 0) (U 1) t) a b =ᵐ[μ]
      SobolevTraceLinear.graphValue (GL 0 t a b-GL 1 t a b) :=
    Eventually.of_forall (fun x => congrArg (fun F : Lp (MatrixFiber rank) 2 μ => F x)
      (left_value_eq G c o y d hBL u U hpositiveL hrL t a b))
  exact covariant_unique isOpen_ball (AL 0 t) _ _ _
    (GeometricRelativeCovariantCurvatureOverlap.left_relative_covariantGradient G c o y d hBL u U hpositiveL hrL t a b)
    (hc.congr ha hf (EventuallyEq.refl _ _))

theorem right_eq_native_transport (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    RR t a b=transport (V 0) (V 1) (hpositiveR 0) (hpositiveR 1) hrR wR sR hR t a b := by
  have hc := transport_covariant (V 0) (V 1) (hpositiveR 0) (hpositiveR 1) hrR wR sR hR t a b
  have hA : ConstructedCurvatureChartCovariant.connectionFour (V 0) wR hR t=AR 0 t := by
    change ConstructedGaugeChartSobolev.connectionFour (e).rightWindow hR (V 0) (projIcc 0 T hT.le t)=_
    rw [projIcc_of_mem hT.le t.property]
    rfl
  have ha : ConstructedCurvatureChartCovariant.connectionFour (V 0) wR hR t =ᵐ[μ] AR 0 t :=
    Eventually.of_forall (fun x => congrArg (fun A : Lp (CoefficientFiber rank) 4 μ => A x) hA)
  have hf : SmoothChartTwoFormH1.values wR sR hR 2 (by norm_num) (nativeValue (V 0) (V 1) t) a b =ᵐ[μ]
      SobolevTraceLinear.graphValue (GR 0 t a b-GR 1 t a b) :=
    Eventually.of_forall (fun x => congrArg (fun F : Lp (MatrixFiber rank) 2 μ => F x)
      (right_value_eq G c o y d hBR u V hpositiveR hrR t a b))
  exact covariant_unique isOpen_ball (AR 0 t) _ _ _
    (GeometricRelativeCovariantCurvatureOverlap.right_relative_covariantGradient G c o y d hBR u V hpositiveR hrR t a b)
    (hc.congr ha hf (EventuallyEq.refl _ _))

theorem norm_left_le_native (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    ‖RL t a b‖≤∑ z : Fin 4×Fin 4,∑ k : Fin 4,
      (valueCoefficient (rank := rank) wL a b z.1 z.2 k*
        ‖ConstructedCovariantCurvatureDifference.value (U 0) (U 1) z.1 z.2 t‖+
      relativeCoefficient (rank := rank) wL a b z.1 z.2*
        ‖ConstructedCovariantCurvatureDifference.relative (U 0) (U 1) (hpositiveL 0) (hpositiveL 1) hrL z.1 z.2 t‖) :=
  (le_of_eq (congrArg norm (left_eq_native_transport G c o y d hBL u U hpositiveL hrL t a b))).trans
    (norm_transport_le wL sL hL (nativeValue (U 0) (U 1) t)
      (nativeRelative (U 0) (U 1) (hpositiveL 0) (hpositiveL 1) hrL t) a b)
theorem norm_right_le_native (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    ‖RR t a b‖≤∑ z : Fin 4×Fin 4,∑ k : Fin 4,
      (valueCoefficient (rank := rank) wR a b z.1 z.2 k*
        ‖ConstructedCovariantCurvatureDifference.value (V 0) (V 1) z.1 z.2 t‖+
      relativeCoefficient (rank := rank) wR a b z.1 z.2*
        ‖ConstructedCovariantCurvatureDifference.relative (V 0) (V 1) (hpositiveR 0) (hpositiveR 1) hrR z.1 z.2 t‖) :=
  (le_of_eq (congrArg norm (right_eq_native_transport G c o y d hBR u V hpositiveR hrR t a b))).trans
    (norm_transport_le wR sR hR (nativeValue (V 0) (V 1) t)
      (nativeRelative (V 0) (V 1) (hpositiveR 0) (hpositiveR 1) hrR t) a b)
end ActualFlows

end
end YangMillsUniqueness.Geometry.GeometricRelativeDerivativeNativeTransport
