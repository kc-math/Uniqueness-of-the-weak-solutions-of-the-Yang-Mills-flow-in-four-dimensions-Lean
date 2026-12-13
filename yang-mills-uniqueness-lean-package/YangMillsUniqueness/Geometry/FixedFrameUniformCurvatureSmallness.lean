import YangMillsUniqueness.Geometry.UniformParentCubicRealization
import YangMillsUniqueness.Geometry.MetricPatchSubdomain
import YangMillsUniqueness.Spatial.InteriorBallUniformSmallness
import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffAbsorption

/-! The SAME fixed-frame curvature has exactly the physical native norm
on every common subdomain. Uniform small physical balls and auxiliary-net
smallness therefore apply to the actual curvature in the reaction bound.
No source smoothness, equation, or small fixed-frame connection is needed. -/
namespace YangMillsUniqueness.Geometry.FixedFrameUniformCurvatureSmallness
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle Topology ENNReal ContDiff BigOperators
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
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
local notation "s" => CompactBundleCover.patches i

omit [T2Space M] in
theorem local_norm_ae (F : Curvature G c) :
    (fun x => ‖MetricRoughGaugeLocalEquation.localCurvature G c i S hG F x‖) =ᵐ[domainMeasure (s).U]
      fun x => ‖CocycleIntrinsicTwoFormL2Space.localValue G c i F x‖ := by
  let hS : ∀ᵐ x ∂domainMeasure (s).U, S x * MatrixFiber.transpose (S x) = 1 :=
    hG.mono (fun x hx => G.orthogonal (S x) hx)
  filter_upwards [TensorCurvatureTransfer.conjugate_ae (FixedOrthogonalConjugationInverse.inverseValue S)
    (CocycleIntrinsicTwoFormL2Space.localValue G c i F)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS),
    FixedOrthogonalConjugationInverse.inverse_orthogonal S hS] with x hx ho
  change ‖TensorCurvatureTransfer.conjugate (FixedOrthogonalConjugationInverse.inverseValue S)
    (CocycleIntrinsicTwoFormL2Space.localValue G c i F)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS) x‖ = _
  rw [hx, TensorCurvatureTransfer.norm_action _ _ ho]

omit [T2Space M] in
theorem norm_subdomain_eq {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ (CompactBundleCover.patches i).U)
    (F : Curvature G c) :
    ‖MetricPatchSubdomain.mapLp (s) hW hWU 2 (MetricRoughGaugeLocalEquation.localCurvature G c i S hG F)‖ =
      ‖MetricPatchSubdomain.mapLp (s) hW hWU 2 (CocycleIntrinsicTwoFormL2Space.localValue G c i F)‖ := by
  simp only [Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [MetricPatchSubdomain.mapLp_ae (s) hW hWU 2
    (MetricRoughGaugeLocalEquation.localCurvature G c i S hG F),
    MetricPatchSubdomain.mapLp_ae (s) hW hWU 2 (CocycleIntrinsicTwoFormL2Space.localValue G c i F),
    ae_restrict_of_ae_restrict_of_subset hWU (local_norm_ae G c i S hG F)] with x hl hr hn
  rw [hl, hr]
  exact hn

omit [T2Space M] in
theorem norm_ball_eq_physical {b : Domain} {r : ℝ}
    (hBU : ball b r ⊆ (CompactBundleCover.patches i).U) (F : Curvature G c) :
    ‖MetricPatchSubdomain.mapLp (s) isOpen_ball hBU 2 (MetricRoughGaugeLocalEquation.localCurvature G c i S hG F)‖ =
      ‖GeometricPhysicalBallData.curvature G c i hBU F‖ :=
  norm_subdomain_eq G c i S hG isOpen_ball hBU F

variable {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)

theorem continuous_curvature : ContinuousOn (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG
    (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t))) (Icc 0 T) :=
  (FixedOrthogonalConjugationInverse.continuous_tensor S
    (hG.mono (fun x hx => G.orthogonal (S x) hx))).comp_continuousOn
    ((CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn u.curvature_continuous)

include hG in
theorem exists_small_ball {b : Domain} (hb : b ∈ (CompactBundleCover.patches i).U)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ (r : ℝ) (_hr : 0 < r) (hBU : ball b (2*r) ⊆ (CompactBundleCover.patches i).U), r < R ∧
      ∀ t ∈ Icc 0 T, ‖MetricPatchSubdomain.mapLp (s) isOpen_ball hBU 2
        (MetricRoughGaugeLocalEquation.localCurvature G c i S hG
          (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))‖ < ε :=
  InteriorBallUniformSmallness.exists_ball (s).open_patch hb
    (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG
      (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
    (continuous_curvature G c i S hG u) hε hR

theorem norm_ball_path_eq {b : Domain} {r : ℝ}
    (hBU : ball b r ⊆ (CompactBundleCover.patches i).U) (t : Icc (0 : ℝ) T) :
    ‖MetricPatchSubdomain.mapLp (s) isOpen_ball hBU 2 (MetricRoughGaugeLocalEquation.localCurvature G c i S hG
      (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))‖ =
      ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u t‖ :=
  norm_ball_eq_physical G c i S hG hBU _

/-- The absorption threshold is fixed by the unchanged parent patch before
choosing the radius. Its actual smallness premise is then derived for
all times on the compact interval, including the original curvature trace. -/
theorem exists_absorption_ball {b : Domain} (hb : b ∈ (CompactBundleCover.patches i).U)
    {R : ℝ} (hR : 0 < R) :
    ∃ (r : ℝ) (_hr : 0 < r) (hBU : ball b (2*r) ⊆ (CompactBundleCover.patches i).U), r < R ∧
      ∀ t ∈ Icc 0 T, ‖MetricPatchSubdomain.mapLp (s) isOpen_ball hBU 2
        (MetricRoughGaugeLocalEquation.localCurvature G c i S hG
          (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))‖ <
        CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank)
          (CompactBundleCover.centers i) (s) :=
  exists_small_ball G c i S hG u hb
    (CutoffVelocityAbsorptionConstants.curvatureThreshold_pos (rank := rank)
      (CompactBundleCover.centers i) (s)) hR

section AuxiliaryNet
variable (v : Model.StruweTemporalSolution (setting G c) z T) {ε : ℝ} (hε : 0 < ε)

/-- The existing actual auxiliary family controls precisely the same
fixed-frame native curvature norm; no new family or gauge is chosen. -/
theorem net_left_lt (a : UniformParentCurvatureNet.Family G c u v ε hε)
    (Q : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches a.1).U))
    (hQ : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches a.1).U, Q x ∈ G.carrier)
    (t : Icc (0 : ℝ) T) :
    ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches a.1) isOpen_ball
      (UniformParentCurvatureNet.inside G c u v ε hε a) 2
      (MetricRoughGaugeLocalEquation.localCurvature G c a.1 Q hQ
        (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))‖ < ε :=
  (norm_ball_path_eq G c a.1 Q hQ u (UniformParentCurvatureNet.inside G c u v ε hε a) t).trans_lt
    (UniformParentCurvatureNet.small_left G c u v ε hε a t)

theorem net_right_lt (a : UniformParentCurvatureNet.Family G c u v ε hε)
    (Q : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches a.1).U))
    (hQ : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches a.1).U, Q x ∈ G.carrier)
    (t : Icc (0 : ℝ) T) :
    ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches a.1) isOpen_ball
      (UniformParentCurvatureNet.inside G c u v ε hε a) 2
      (MetricRoughGaugeLocalEquation.localCurvature G c a.1 Q hQ
        (CocycleFiniteCurvatureHilbert.curvature G c (v.connection t)))‖ < ε :=
  (norm_ball_path_eq G c a.1 Q hQ v (UniformParentCurvatureNet.inside G c u v ε hε a) t).trans_lt
    (UniformParentCurvatureNet.small_right G c u v ε hε a t)
end AuxiliaryNet

end
end YangMillsUniqueness.Geometry.FixedFrameUniformCurvatureSmallness
