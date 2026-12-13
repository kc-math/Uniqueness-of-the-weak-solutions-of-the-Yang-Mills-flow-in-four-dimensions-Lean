import YangMillsUniqueness.Geometry.GeometricCovariantCurvatureOverlap
import YangMillsUniqueness.Geometry.GeometricCurvatureOverlapEnergy
import YangMillsUniqueness.Gauge.NodeHigherCovariantCurvatureRegularity
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureChartCritical

/-! Genuine common-coordinate L2 transfer of the relative covariant
curvature derivative. Both connection differences and the discrepancy
times the second covariant derivative are retained. -/
namespace YangMillsUniqueness.Geometry.GeometricRelativeCovariantCurvatureOverlap
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (x : Domain) (s : ℝ) : IsFiniteMeasure (domainMeasure (ball x s)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private theorem square_four {x a b c d : ℝ} (hx : 0≤x) (h : x≤a+b+c+d) :
    x^2≤4*(a^2+b^2+c^2+d^2) := by
  have hs := pow_le_pow_left₀ hx h 2
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

section NativeComparison
variable {rank : ℕ} {μ : Measure Domain}

def coefficientComponent {p : ℝ≥0∞} [Fact (1≤p)] (k : Fin 4)
    (C : Lp (CoefficientFiber rank) p μ) : Lp (MatrixFiber rank) p μ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k).compLpL p μ C
local notation "comp" => coefficientComponent (μ := μ)

theorem coefficientComponent_ae {p : ℝ≥0∞} [Fact (1≤p)] (k : Fin 4)
    (C : Lp (CoefficientFiber rank) p μ) : comp k C =ᵐ[μ] fun y => C y k :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k).coeFn_compLpL C

theorem sum_component_sq (C : Lp (CoefficientFiber rank) 2 μ) :
    (∑ k : Fin 4,‖comp k C‖^2)=‖C‖^2 := by
  have he : HilbertArrayLp.assemble μ 2 (fun k : Fin 4 => comp k C)=C := by
    apply Lp.ext
    filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun k : Fin 4 => comp k C),
      ae_all_iff.mpr (fun k : Fin 4 => coefficientComponent_ae k C)] with y ha hc
    rw [ha]
    exact PiLp.ext hc
  have hn := HilbertArrayLp.norm_assemble_two_sq μ (fun k : Fin 4 => comp k C)
  rw [he] at hn
  exact hn.symm

theorem component_sub (k : Fin 4) (C D : Lp (CoefficientFiber rank) 2 μ) :
    comp k (C-D)=comp k C-comp k D := map_sub _ _ _
theorem component_add (k : Fin 4) (C D : Lp (CoefficientFiber rank) 2 μ) :
    comp k (C+D)=comp k C+comp k D := map_add _ _ _

theorem component_conjugate (Q : Lp (MatrixFiber rank) 2 μ)
    (hQ : ∀ᵐ y ∂μ,Q y*MatrixFiber.transpose (Q y)=1)
    (C : Lp (CoefficientFiber rank) 2 μ) (k : Fin 4) :
    comp k (FixedOrthogonalConjugation.coefficient Q hQ C)=
      ContinuousCurvatureTransfer.curvatureL2 Q (comp k C) hQ := by
  apply Lp.ext
  filter_upwards [coefficientComponent_ae k
      (FixedOrthogonalConjugation.coefficient Q hQ C),
    coefficientComponent_ae k C,
    FixedOrthogonalConjugation.coefficient_ae Q hQ C,
    ContinuousCurvatureTransfer.curvatureL2_ae Q (comp k C) hQ] with y hr hl hc hv
  exact hr.trans ((congrArg (fun Z : CoefficientFiber rank => Z k) hc).trans
    ((congrArg (fun F : MatrixFiber rank => MatrixFiber.transpose (Q y)*F*Q y) hl).symm.trans hv.symm))

variable (Q₀ Q₁ : Lp (MatrixFiber rank) 2 μ)
  (hQ₀ : ∀ᵐ y ∂μ,Q₀ y*MatrixFiber.transpose (Q₀ y)=1)
  (hQ₁ : ∀ᵐ y ∂μ,Q₁ y*MatrixFiber.transpose (Q₁ y)=1)
  (L₀ L₁ R₀ R₁ RL RR : Lp (CoefficientFiber rank) 2 μ)
  (bL bR : Lp (CoefficientFiber rank) 4 μ)
  (FL FR H : Lp (MatrixFiber rank) 4 μ)
  (Cfour : Fin 4 → Lp (MatrixFiber rank) 4 μ)
  (hH : H =ᵐ[μ] fun y => Q₁ y-Q₀ y)
  (hC : ∀ k,Cfour k =ᵐ[μ] coefficientComponent k L₁)
  (hR₀ : R₀=FixedOrthogonalConjugation.coefficient Q₀ hQ₀ L₀)
  (hR₁ : R₁=FixedOrthogonalConjugation.coefficient Q₁ hQ₁ L₁)
  (hL : L₀-L₁=RL+WeakNeumannSolver.bracketL μ bL FL)
  (hR : R₀-R₁=RR+WeakNeumannSolver.bracketL μ bR FR)

include hH hC hR₀ hR₁ hL hR in
theorem norm_component_relative_le (k : Fin 4) :
    ‖comp k RR‖≤‖comp k RL‖+‖comp k (WeakNeumannSolver.bracketL μ bL FL)‖+
      2*‖H‖*‖Cfour k‖+‖comp k (WeakNeumannSolver.bracketL μ bR FR)‖ := by
  have hc₀ := component_conjugate Q₀ hQ₀ L₀ k
  have hc₁ := component_conjugate Q₁ hQ₁ L₁ k
  have hn := LpCurvatureOverlapEstimate.norm_curvature_difference_le Q₀ Q₁
    (comp k L₀) (comp k L₁) hQ₀ hQ₁ H (Cfour k) hH (hC k)
  have ht : ‖comp k R₀-comp k R₁‖≤‖comp k L₀-comp k L₁‖+2*‖H‖*‖Cfour k‖ := by
    rw [hR₀,hR₁,hc₀,hc₁,norm_sub_rev]
    exact hn.trans_eq (congrArg (fun z : ℝ => z+2*‖H‖*‖Cfour k‖) (norm_sub_rev _ _))
  have hRL : comp k L₀-comp k L₁=comp k RL+comp k (WeakNeumannSolver.bracketL μ bL FL) :=
    (component_sub k L₀ L₁).symm.trans
      ((congrArg (comp k) hL).trans (component_add k RL _))
  have hRR : comp k R₀-comp k R₁=comp k RR+comp k (WeakNeumannSolver.bracketL μ bR FR) :=
    (component_sub k R₀ R₁).symm.trans
      ((congrArg (comp k) hR).trans (component_add k RR _))
  have hr : comp k RR=(comp k R₀-comp k R₁)-comp k (WeakNeumannSolver.bracketL μ bR FR) := by
    rw [hRR,add_sub_cancel_right]
  calc
    _ = ‖(comp k R₀-comp k R₁)-comp k (WeakNeumannSolver.bracketL μ bR FR)‖ := congrArg norm hr
    _ ≤ ‖comp k R₀-comp k R₁‖+‖comp k (WeakNeumannSolver.bracketL μ bR FR)‖ := norm_sub_le _ _
    _ ≤ (‖comp k L₀-comp k L₁‖+2*‖H‖*‖Cfour k‖)+‖comp k (WeakNeumannSolver.bracketL μ bR FR)‖ :=
      add_le_add_left ht _
    _ ≤ _ := by rw [hRL]; linarith [norm_add_le (comp k RL) (comp k (WeakNeumannSolver.bracketL μ bL FL))]

include hH hC hR₀ hR₁ hL hR in
theorem norm_relative_sq_le : ‖RR‖^2≤4*‖RL‖^2+
    16*‖H‖^2*(∑ k : Fin 4,‖Cfour k‖^2)+
    16*‖bL‖^2*‖FL‖^2+16*‖bR‖^2*‖FR‖^2 := by
  have hk (k : Fin 4) : ‖comp k RR‖^2≤4*‖comp k RL‖^2+
      4*‖comp k (WeakNeumannSolver.bracketL μ bL FL)‖^2+
      16*‖H‖^2*‖Cfour k‖^2+4*‖comp k (WeakNeumannSolver.bracketL μ bR FR)‖^2 := by
    have h := square_four (norm_nonneg (comp k RR))
      (norm_component_relative_le Q₀ Q₁ hQ₀ hQ₁ L₀ L₁ R₀ R₁ RL RR bL bR FL FR H Cfour hH hC hR₀ hR₁ hL hR k)
    nlinarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hk k)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,
    sum_component_sq] at hs
  have hbL := pow_le_pow_left₀ (norm_nonneg (WeakNeumannSolver.bracketL μ bL FL))
    (WeakNeumannSolver.norm_bracketL_le μ bL FL) 2
  have hbR := pow_le_pow_left₀ (norm_nonneg (WeakNeumannSolver.bracketL μ bR FR))
    (WeakNeumannSolver.norm_bracketL_le μ bR FR) 2
  nlinarith only [hs,hbL,hbR]
end NativeComparison

section GraphDifference
variable {rank : ℕ} (x : Domain) {s : ℝ} (hs : 0<s)
local notation "μ" => domainMeasure (ball x s)

theorem critical_sub (F₀ F₁ : SobolevTraceLinear.Space rank x s) :
    ThirdSobolevH1Multiplier.testFour x hs (F₀-F₁)=
      ThirdSobolevH1Multiplier.testFour x hs F₀-ThirdSobolevH1Multiplier.testFour x hs F₁ := by
  have hv : SobolevTraceLinear.graphValue (F₀-F₁)=
      SobolevTraceLinear.graphValue F₀-SobolevTraceLinear.graphValue F₁ := map_sub _ _ _
  apply Lp.ext
  filter_upwards [ThirdSobolevH1Multiplier.testFour_ae x hs (F₀-F₁),
    Lp.coeFn_sub (SobolevTraceLinear.graphValue F₀) (SobolevTraceLinear.graphValue F₁),
    Lp.coeFn_sub (ThirdSobolevH1Multiplier.testFour x hs F₀) (ThirdSobolevH1Multiplier.testFour x hs F₁),
    ThirdSobolevH1Multiplier.testFour_ae x hs F₀,ThirdSobolevH1Multiplier.testFour_ae x hs F₁]
    with y hc hsub hfour h₀ h₁
  have he := (congrArg (fun Z : Lp (MatrixFiber rank) 2 μ => Z y) hv).trans hsub
  exact hc.trans (he.trans ((congrArg₂ (fun A B : MatrixFiber rank => A-B) h₀ h₁).symm.trans hfour.symm))

theorem covariant_difference_eq (A₀ A₁ : Lp (CoefficientFiber rank) 4 μ)
    (F₀ F₁ : SobolevTraceLinear.Space rank x s) :
    CriticalWeakCovariantTransfer.covariant x hs A₀ F₀-CriticalWeakCovariantTransfer.covariant x hs A₁ F₁=
      CriticalWeakCovariantTransfer.covariant x hs A₀ (F₀-F₁)+
        WeakNeumannSolver.bracketL μ (A₀-A₁) (ThirdSobolevH1Multiplier.testFour x hs F₁) := by
  simp only [CriticalWeakCovariantTransfer.covariant,critical_sub x hs F₀ F₁,map_sub,
    sub_apply]
  abel

theorem has_covariantGradient (A : Lp (CoefficientFiber rank) 4 μ)
    (F : SobolevTraceLinear.Space rank x s) :
    WeakCovariantGauge.HasCovariantGradient (ball x s) A (SobolevTraceLinear.graphValue F)
      (CriticalWeakCovariantTransfer.covariant x hs A F) := by
  apply SmoothWeakGradient.weakGradient_congr (SobolevTraceLinear.weak_gradient F) (EventuallyEq.refl _ _)
  filter_upwards [CriticalWeakCovariantTransfer.covariant_ae x hs A F] with y hy
  apply PiLp.ext
  intro k
  change SobolevTraceLinear.graphGradient F y k=
    CriticalWeakCovariantTransfer.covariant x hs A F y k-⁅A y k,SobolevTraceLinear.graphValue F y⁆
  rw [hy k,add_sub_cancel_right]
end GraphDifference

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

def leftGraph (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : SobolevTraceLinear.Space rank y d.radius :=
  GeometricCovariantCurvatureOverlap.leftGraph G c o y d hBL (u k) (U k) (hpositiveL k) hrL t a b
def rightGraph (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : SobolevTraceLinear.Space rank y d.radius :=
  GeometricCovariantCurvatureOverlap.rightGraph G c o y d hBR (u k) (V k) (hpositiveR k) hrR t a b
local notation "GL" => leftGraph G c o y d hBL u U hpositiveL hrL
local notation "GR" => rightGraph G c o y d hBR u V hpositiveR hrR

def leftConnection (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  GeometricSpatialOverlapGauge.leftConnectionFour G c o y d hBL (u k) (U k) t
def rightConnection (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  GeometricSpatialOverlapGauge.rightConnectionFour G c o y d hBR (u k) (V k) t
local notation "AL" => leftConnection G c o y d hBL u U
local notation "AR" => rightConnection G c o y d hBR u V

def leftCovariant (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  GeometricCovariantCurvatureOverlap.leftCovariant G c o y d hBL (u k) (U k) (hpositiveL k) hrL t a b
def rightCovariant (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  GeometricCovariantCurvatureOverlap.rightCovariant G c o y d hBR (u k) (V k) (hpositiveR k) hrR t a b
local notation "CL" => leftCovariant G c o y d hBL u U hpositiveL hrL
local notation "CR" => rightCovariant G c o y d hBR u V hpositiveR hrR

def leftRelative (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  CriticalWeakCovariantTransfer.covariant y d.positive (AL 0 t) (GL 0 t a b-GL 1 t a b)
def rightRelative (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  CriticalWeakCovariantTransfer.covariant y d.positive (AR 0 t) (GR 0 t a b-GR 1 t a b)
def leftCritical (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  ThirdSobolevH1Multiplier.testFour y d.positive (GL 1 t a b)
def rightCritical (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  ThirdSobolevH1Multiplier.testFour y d.positive (GR 1 t a b)
local notation "RL" => leftRelative G c o y d hBL u U hpositiveL hrL
local notation "RR" => rightRelative G c o y d hBR u V hpositiveR hrR
local notation "FL" => leftCritical G c o y d hBL u U hpositiveL hrL
local notation "FR" => rightCritical G c o y d hBR u V hpositiveR hrR

theorem left_relative_covariantGradient (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (ball y d.radius) (AL 0 t)
      (SobolevTraceLinear.graphValue (GL 0 t a b-GL 1 t a b)) (RL t a b) :=
  has_covariantGradient y d.positive (AL 0 t) (GL 0 t a b-GL 1 t a b)
theorem right_relative_covariantGradient (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (ball y d.radius) (AR 0 t)
      (SobolevTraceLinear.graphValue (GR 0 t a b-GR 1 t a b)) (RR t a b) :=
  has_covariantGradient y d.positive (AR 0 t) (GR 0 t a b-GR 1 t a b)

theorem left_difference_eq (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    CL 0 t a b-CL 1 t a b=RL t a b+WeakNeumannSolver.bracketL μ (AL 0 t-AL 1 t) (FL t a b) :=
  covariant_difference_eq y d.positive (AL 0 t) (AL 1 t) (GL 0 t a b) (GL 1 t a b)
theorem right_difference_eq (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    CR 0 t a b-CR 1 t a b=RR t a b+WeakNeumannSolver.bracketL μ (AR 0 t-AR 1 t) (FR t a b) :=
  covariant_difference_eq y d.positive (AR 0 t) (AR 1 t) (GR 0 t a b) (GR 1 t a b)

def overlapClass (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 2 μ :=
  GeometricCurvatureOverlapEnergy.overlapClass G c e hBL hBR hL hR u U V k t
def endpoint (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 4 μ :=
  GeometricCurvatureOverlapEnergy.endpoint G c e hBL hBR hL hR u U V t
local notation "Q" => overlapClass G c o y d hBL hBR u U V
local notation "H" => endpoint G c o y d hBL hBR u U V
theorem overlapClass_orthogonal (k : Fin 2) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂μ,Q k t x*MatrixFiber.transpose (Q k t x)=1 :=
  GeometricCurvatureOverlapEnergy.overlapClass_orthogonal G c e hBL hBR hL hR u U V k t
theorem endpoint_negative_ae (t : Icc (0 : ℝ) T) : -H t =ᵐ[μ] fun x => Q 1 t x-Q 0 t x :=
  GeometricCurvatureOverlapEnergy.endpoint_negative_ae G c e hBL hBR hL hR u U V t

theorem covariant_conjugate (k : Fin 2) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    CR k t a b=FixedOrthogonalConjugation.coefficient (Q k t)
      (overlapClass_orthogonal G c o y d hBL hBR u U V k t) (CL k t a b) := by
  apply Lp.ext
  filter_upwards [GeometricCovariantCurvatureOverlap.covariant_ae G c o y d hBL hBR (u k) (U k) (V k)
      (hpositiveL k) (hpositiveR k) hrL hrR t ht a b,
    GeometricCurvatureOverlapEnergy.overlapClass_geometric_ae G c e hBL hBR hL hR u U V k t,
    FixedOrthogonalConjugation.coefficient_ae (Q k t)
      (overlapClass_orthogonal G c o y d hBL hBR u U V k t) (CL k t a b)] with x hc hQ he
  apply PiLp.ext
  intro m
  have hm := congrArg (fun Z : CoefficientFiber rank => Z m) he
  change FixedOrthogonalConjugation.coefficient (Q k t)
      (overlapClass_orthogonal G c o y d hBL hBR u U V k t) (CL k t a b) x m=
    MatrixFiber.transpose (Q k t x)*CL k t a b x m*Q k t x at hm
  change Q k t x=_ at hQ
  rw [hQ] at hm
  exact (hc m).trans hm.symm

def secondDerivativeCritical (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b k : Fin 4) :
    Lp (MatrixFiber rank) 4 μ :=
  ConstructedHigherCurvatureChartCritical.critical (U 1) (hpositiveL 1) hrL wL
    (GeometricCovariantCurvatureOverlap.leftSmooth G c o y d) hL
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) a b k
theorem secondDerivativeCritical_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b k : Fin 4) :
    secondDerivativeCritical G c o y d hBL u U hpositiveL hrL t ht a b k =ᵐ[μ]
      coefficientComponent k (CL 1 t a b) := by
  have hn := GeometricCovariantCurvatureOverlap.leftCovariant_eq_native G c o y d hBL (u 1) (U 1)
    (hpositiveL 1) hrL t a b
  filter_upwards [ConstructedHigherCurvatureChartCritical.critical_ae (U 1) (hpositiveL 1) hrL wL
      (GeometricCovariantCurvatureOverlap.leftSmooth G c o y d) hL
      (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) a b k,
    coefficientComponent_ae k (CL 1 t a b)] with x hc hp
  exact hc.trans ((congrArg (fun Z : Lp (CoefficientFiber rank) 2 μ => Z x k) hn).symm.trans hp.symm)

theorem relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ‖RR t a b‖^2≤4*‖RL t a b‖^2+
      16*‖H t‖^2*(∑ k : Fin 4,‖secondDerivativeCritical G c o y d hBL u U hpositiveL hrL t ht a b k‖^2)+
      16*‖AL 0 t-AL 1 t‖^2*‖FL t a b‖^2+
      16*‖AR 0 t-AR 1 t‖^2*‖FR t a b‖^2 := by
  have he := norm_relative_sq_le (Q 0 t) (Q 1 t)
    (overlapClass_orthogonal G c o y d hBL hBR u U V 0 t)
    (overlapClass_orthogonal G c o y d hBL hBR u U V 1 t)
    (CL 0 t a b) (CL 1 t a b) (CR 0 t a b) (CR 1 t a b) (RL t a b) (RR t a b)
    (AL 0 t-AL 1 t) (AR 0 t-AR 1 t) (FL t a b) (FR t a b) (-H t)
    (secondDerivativeCritical G c o y d hBL u U hpositiveL hrL t ht a b)
    (endpoint_negative_ae G c o y d hBL hBR u U V t)
    (secondDerivativeCritical_ae G c o y d hBL u U hpositiveL hrL t ht a b)
    (covariant_conjugate G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR 0 t ht a b)
    (covariant_conjugate G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR 1 t ht a b)
    (left_difference_eq G c o y d hBL u U hpositiveL hrL t a b)
    (right_difference_eq G c o y d hBR u V hpositiveR hrR t a b)
  simpa only [norm_neg] using he

def leftRelativeEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖RL t a b‖^2
def rightRelativeEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖RR t a b‖^2
def secondDerivativeCriticalEnergy (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ℝ :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ k : Fin 4,
    ‖secondDerivativeCritical G c o y d hBL u U hpositiveL hrL t ht a b k‖^2
def secondLeftCriticalEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖FL t a b‖^2
def secondRightCriticalEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖FR t a b‖^2

theorem total_relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    rightRelativeEnergy G c o y d hBR u V hpositiveR hrR t≤
      4*leftRelativeEnergy G c o y d hBL u U hpositiveL hrL t+
      16*‖H t‖^2*secondDerivativeCriticalEnergy G c o y d hBL u U hpositiveL hrL t ht+
      16*‖AL 0 t-AL 1 t‖^2*secondLeftCriticalEnergy G c o y d hBL u U hpositiveL hrL t+
      16*‖AR 0 t-AR 1 t‖^2*secondRightCriticalEnergy G c o y d hBR u V hpositiveR hrR t := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
      relative_energy_le G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht a b))
  simpa only [leftRelativeEnergy,rightRelativeEnergy,secondDerivativeCriticalEnergy,
    secondLeftCriticalEnergy,secondRightCriticalEnergy,Finset.sum_add_distrib,←Finset.mul_sum] using hs
end ActualFlows

end
end YangMillsUniqueness.Geometry.GeometricRelativeCovariantCurvatureOverlap
