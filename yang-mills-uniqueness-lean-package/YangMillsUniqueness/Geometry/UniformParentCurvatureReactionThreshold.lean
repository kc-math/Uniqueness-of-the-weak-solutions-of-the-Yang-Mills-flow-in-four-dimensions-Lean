import YangMillsUniqueness.Geometry.FixedRoughSmoothCurvatureSecondEstimate
import YangMillsUniqueness.Geometry.MetricNestedBallQuarticEstimate
import YangMillsUniqueness.Geometry.UniformParentWeightedVelocityDissipation

/-! One genuine full-Hessian reaction threshold is fixed from canonical
parent geometry and the existing uniform overlap bound BEFORE flows,
adaptive radii, cutoffs or family cardinalities are chosen. -/
namespace YangMillsUniqueness.Geometry.UniformParentCurvatureReactionThreshold
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def parentCoefficient (i : Index G c) : ℝ :=
  MetricCurvatureSecondEstimate.quarticConstant (CompactBundleCover.centers i) (CompactBundleCover.patches i)*
    MetricNestedBallQuarticEstimate.leadingConstant (CompactBundleCover.centers i) (CompactBundleCover.patches i)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem parentCoefficient_nonneg (i : Index G c) : 0≤parentCoefficient G c i := by
  have hQ := (MetricCurvatureSecondEstimate.constants_nonneg (rank := rank)
    (CompactBundleCover.centers i) (CompactBundleCover.patches i)).2.1
  have hL := MetricIntrinsicCurvatureKatoEstimate.secondFactor_nonneg
    (CompactBundleCover.centers i) (CompactBundleCover.patches i)
  unfold parentCoefficient MetricNestedBallQuarticEstimate.leadingConstant
  positivity

def coefficientSum : ℝ := ∑ i : Index G c,parentCoefficient G c i

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem coefficientSum_nonneg : 0≤coefficientSum G c :=
  Finset.sum_nonneg (fun i _ => parentCoefficient_nonneg G c i)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem parentCoefficient_le (i : Index G c) : parentCoefficient G c i≤coefficientSum G c :=
  Finset.single_le_sum (fun j _ => parentCoefficient_nonneg G c j) (Finset.mem_univ i)

def totalCoefficient : ℝ := coefficientSum G c*(UniformParentCurvatureNet.multiplicityBound G c : ℝ)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem totalCoefficient_nonneg : 0≤totalCoefficient G c :=
  mul_nonneg (coefficientSum_nonneg G c) (Nat.cast_nonneg _)

def denominator : ℝ := 4*(totalCoefficient G c+1)+1

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem denominator_pos : 0<denominator G c := by
  unfold denominator
  linarith [totalCoefficient_nonneg G c]

/-- All three caps are fixed before choosing a flow or radius. -/
def delta : ℝ := min (UniformParentVelocityAbsorptionThreshold.delta G c)
  (min 1 (1/denominator G c))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem delta_pos : 0<delta G c :=
  lt_min (UniformParentVelocityAbsorptionThreshold.delta_pos G c)
    (lt_min (by norm_num) (div_pos (by norm_num) (denominator_pos G c)))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem delta_le_velocity : delta G c≤UniformParentVelocityAbsorptionThreshold.delta G c := min_le_left _ _

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem delta_le_one : delta G c≤1 := (min_le_right _ _).trans (min_le_left _ _)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem delta_le_reciprocal : delta G c≤1/denominator G c :=
  (min_le_right _ _).trans (min_le_right _ _)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem epsilon_le_delta : UniformParentCubicRealization.epsilon rank (delta G c)≤delta G c :=
  (UniformParentVelocityAbsorptionThreshold.epsilon_le_half (delta_pos G c).le).trans
    (by linarith [delta_pos G c])

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem epsilon_sq_le_delta : UniformParentCubicRealization.epsilon rank (delta G c)^2≤delta G c := by
  have hε0 := (UniformParentCubicRealization.epsilon_pos rank (delta_pos G c)).le
  have hε := epsilon_le_delta G c
  have hε1 := hε.trans (delta_le_one G c)
  calc
    _ ≤ 1*UniformParentCubicRealization.epsilon rank (delta G c) := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hε1 hε0
    _ ≤ _ := by simpa only [one_mul] using hε

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem total_times_delta_le : totalCoefficient G c*delta G c≤1/4 := by
  have h := (le_div_iff₀ (denominator_pos G c)).mp (delta_le_reciprocal G c)
  have he : delta G c*denominator G c=4*(totalCoefficient G c*delta G c)+5*delta G c := by
    unfold denominator
    ring
  rw [he] at h
  linarith [delta_pos G c]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
/-- The native curvature norm squared remains explicit in the reaction. -/
theorem global_coefficient_le :
    coefficientSum G c*UniformParentCubicRealization.epsilon rank (delta G c)^2*
      (UniformParentCurvatureNet.multiplicityBound G c : ℝ)≤1/4 := by
  calc
    _ = totalCoefficient G c*UniformParentCubicRealization.epsilon rank (delta G c)^2 := by
      unfold totalCoefficient
      ring
    _ ≤ totalCoefficient G c*delta G c :=
      mul_le_mul_of_nonneg_left (epsilon_sq_le_delta G c) (totalCoefficient_nonneg G c)
    _ ≤ _ := total_times_delta_le G c

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem norm_coefficient_le (i : Index G c) {q : ℝ} (hq0 : 0≤q)
    (hq : q≤UniformParentCubicRealization.epsilon rank (delta G c)) :
    parentCoefficient G c i*q^2*(UniformParentCurvatureNet.multiplicityBound G c : ℝ)≤1/4 := by
  have hε0 := (UniformParentCubicRealization.epsilon_pos rank (delta_pos G c)).le
  have hq2 := pow_le_pow_left₀ hq0 hq 2
  have h1 := mul_le_mul_of_nonneg_left hq2 (parentCoefficient_nonneg G c i)
  have h2 := mul_le_mul_of_nonneg_right (parentCoefficient_le G c i)
    (pow_nonneg hε0 2)
  exact (mul_le_mul_of_nonneg_right (h1.trans h2) (Nat.cast_nonneg _)).trans (global_coefficient_le G c)

variable {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
abbrev Family := UniformParentCubicRealization.Family G c (delta G c) (delta_pos G c) u v
local notation "inside" => UniformParentCubicRealization.inside G c (delta G c) (delta_pos G c) u v
local notation "flow" => GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v

theorem native_lt_epsilon (k : Bool) (a : Family G c u v)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches a.1).U))
    (hS : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches a.1).U,S x∈G.carrier)
    (t : Icc (0 : ℝ) T) :
    ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches a.1) isOpen_ball (inside a) 2
      (MetricRoughGaugeLocalEquation.localCurvature G c a.1 S hS
        (CocycleFiniteCurvatureHilbert.curvature G c ((flow k).connection t)))‖<
      UniformParentCubicRealization.epsilon rank (delta G c) := by
  cases k with
  | false => exact (FixedFrameUniformCurvatureSmallness.net_left_lt G c u v
      (UniformParentCubicRealization.epsilon_pos rank (delta_pos G c)) a S hS t)
  | true => exact (FixedFrameUniformCurvatureSmallness.net_right_lt G c u v
      (UniformParentCubicRealization.epsilon_pos rank (delta_pos G c)) a S hS t)

theorem native_le_one (k : Bool) (a : Family G c u v)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches a.1).U))
    (hS : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches a.1).U,S x∈G.carrier)
    (t : Icc (0 : ℝ) T) :
    ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches a.1) isOpen_ball (inside a) 2
      (MetricRoughGaugeLocalEquation.localCurvature G c a.1 S hS
        (CocycleFiniteCurvatureHilbert.curvature G c ((flow k).connection t)))‖≤1 :=
  ((native_lt_epsilon G c u v k a S hS t).le.trans (epsilon_le_delta G c)).trans (delta_le_one G c)

theorem native_reaction_coefficient_le (k : Bool) (a : Family G c u v)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches a.1).U))
    (hS : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches a.1).U,S x∈G.carrier)
    (t : Icc (0 : ℝ) T) :
    parentCoefficient G c a.1*
      ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches a.1) isOpen_ball (inside a) 2
        (MetricRoughGaugeLocalEquation.localCurvature G c a.1 S hS
          (CocycleFiniteCurvatureHilbert.curvature G c ((flow k).connection t)))‖^2*
        (UniformParentCurvatureNet.multiplicityBound G c : ℝ)≤1/4 :=
  norm_coefficient_le G c a.1 (norm_nonneg _) (native_lt_epsilon G c u v k a S hS t).le

end
end YangMillsUniqueness.Geometry.UniformParentCurvatureReactionThreshold
