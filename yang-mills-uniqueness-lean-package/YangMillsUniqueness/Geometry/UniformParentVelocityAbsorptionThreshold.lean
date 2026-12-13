import YangMillsUniqueness.Geometry.FixedFrameUniformCurvatureSmallness

/-! One threshold is chosen from the actual finite canonical parents
before any flow or radius. The EXISTING auxiliary cubic family at this
explicit parameter then satisfies the actual velocity reaction threshold
on every ball and at every time, in any proper fixed frame. -/
namespace YangMillsUniqueness.Geometry.UniformParentVelocityAbsorptionThreshold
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

def parentThreshold (i : Index G c) : ℝ :=
  CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank)
    (CompactBundleCover.centers i) (CompactBundleCover.patches i)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem parentThreshold_pos (i : Index G c) : 0 < parentThreshold G c i :=
  CutoffVelocityAbsorptionConstants.curvatureThreshold_pos (rank := rank)
    (CompactBundleCover.centers i) (CompactBundleCover.patches i)

def inverseSum : ℝ := ∑ i : Index G c, (parentThreshold G c i)⁻¹

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem inverseSum_nonneg : 0 ≤ inverseSum G c :=
  Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (parentThreshold_pos G c i).le)

/-- Fixed solely from the unchanged finite canonical parents and rank. -/
def delta : ℝ := 1 / (inverseSum G c + 1)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem delta_pos : 0 < delta G c :=
  div_pos (by norm_num) (by linarith [inverseSum_nonneg G c])

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem delta_lt_parent (i : Index G c) : delta G c < parentThreshold G c i := by
  have hs : (parentThreshold G c i)⁻¹ ≤ inverseSum G c :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (parentThreshold_pos G c j).le) (Finset.mem_univ i)
  have hm := mul_le_mul_of_nonneg_left hs (parentThreshold_pos G c i).le
  rw [mul_inv_cancel₀ (parentThreshold_pos G c i).ne'] at hm
  change 1 / (inverseSum G c + 1) < _
  exact (div_lt_iff₀ (show 0 < inverseSum G c + 1 by linarith [inverseSum_nonneg G c])).mpr
    (by nlinarith [parentThreshold_pos G c i])

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem cubicThreshold_le {δ : ℝ} (hδ : 0 ≤ δ) : NodeIntrinsicCubicEnergy.curvatureThreshold δ ≤ δ := by
  have hd : 0 < 12 * (SmoothBallSobolev.smoothConstant : ℝ) ^ 2 + 1 := by positivity
  unfold NodeIntrinsicCubicEnergy.curvatureThreshold
  apply (div_le_iff₀ hd).mpr
  nlinarith [sq_nonneg (SmoothBallSobolev.smoothConstant : ℝ)]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem epsilon_le_half {δ : ℝ} (hδ : 0 ≤ δ) :
    UniformParentCubicRealization.epsilon rank δ ≤ δ / 2 := by
  unfold UniformParentCubicRealization.epsilon
  exact div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (cubicThreshold_le hδ)) (by norm_num)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem epsilon_lt_parent (i : Index G c) :
    UniformParentCubicRealization.epsilon rank (delta G c) < parentThreshold G c i :=
  (epsilon_le_half (delta_pos G c).le).trans_lt
    ((show delta G c / 2 < delta G c by linarith [delta_pos G c]).trans (delta_lt_parent G c i))

variable {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T)

/-- Exactly the existing family with its newly explicit fixed-parent
parameter. No prior family, output, radius or cutoff is overwritten. -/
abbrev Family := UniformParentCubicRealization.Family G c (delta G c) (delta_pos G c) u v

theorem left_native_lt (a : Family G c u v)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches a.1).U))
    (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches a.1).U, S x ∈ G.carrier)
    (t : Icc (0 : ℝ) T) :
    ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches a.1) isOpen_ball
      (UniformParentCubicRealization.inside G c (delta G c) (delta_pos G c) u v a) 2
      (MetricRoughGaugeLocalEquation.localCurvature G c a.1 S hG
        (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))‖ <
      CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank)
        (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1) :=
  (FixedFrameUniformCurvatureSmallness.net_left_lt G c u v
    (UniformParentCubicRealization.epsilon_pos rank (delta_pos G c)) a S hG t).trans
    (epsilon_lt_parent G c a.1)

theorem right_native_lt (a : Family G c u v)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches a.1).U))
    (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches a.1).U, S x ∈ G.carrier)
    (t : Icc (0 : ℝ) T) :
    ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches a.1) isOpen_ball
      (UniformParentCubicRealization.inside G c (delta G c) (delta_pos G c) u v a) 2
      (MetricRoughGaugeLocalEquation.localCurvature G c a.1 S hG
        (CocycleFiniteCurvatureHilbert.curvature G c (v.connection t)))‖ <
      CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank)
        (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1) :=
  (FixedFrameUniformCurvatureSmallness.net_right_lt G c u v
    (UniformParentCubicRealization.epsilon_pos rank (delta_pos G c)) a S hG t).trans
    (epsilon_lt_parent G c a.1)

end
end YangMillsUniqueness.Geometry.UniformParentVelocityAbsorptionThreshold
