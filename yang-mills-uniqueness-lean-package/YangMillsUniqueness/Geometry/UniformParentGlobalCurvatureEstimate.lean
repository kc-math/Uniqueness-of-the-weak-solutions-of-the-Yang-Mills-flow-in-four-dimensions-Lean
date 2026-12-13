import YangMillsUniqueness.Geometry.UniformParentLiteralCurvatureEnergy
import YangMillsUniqueness.Geometry.UniformParentCurvatureReactionThreshold
import YangMillsUniqueness.Geometry.FixedRoughSmoothNestedBallSecondEstimate

/-! Actual full-curvature second energy after SAME-net cover summation
and genuine fixed-N0 reaction absorption. The source images remain the
supplied proper joint orbits; no analytic estimate is assumed. -/
namespace YangMillsUniqueness.Geometry.UniformParentGlobalCurvatureEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

theorem finite_weighted_sum_le {α : Type*} [Fintype α] (c f : α → ℝ)
    (hc : ∀ a,0≤c a) (hf : ∀ a,0≤f a) :
    (∑ a,c a*f a)≤(∑ a,c a)*(∑ a,f a) := by
  have h (a : α) : c a≤∑ b,c b := Finset.single_le_sum (fun b _ => hc b) (Finset.mem_univ a)
  exact (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (h a) (hf a))).trans_eq
    (Finset.mul_sum Finset.univ f (∑ a,c a)).symm

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
local notation "δ" => UniformParentCurvatureReactionThreshold.delta G c
local notation "hδ" => UniformParentCurvatureReactionThreshold.delta_pos G c
local notation "Family" => UniformParentCurvatureReactionThreshold.Family G c u v
local notation "center" => UniformParentCubicRealization.center G c δ hδ u v
local notation "radius" => UniformParentCubicRealization.radius G c δ hδ u v
local notation "positive" => UniformParentCubicRealization.positive G c δ hδ u v
local notation "inside" => UniformParentCubicRealization.inside G c δ hδ u v
local notation "N₀" => (UniformParentCurvatureNet.multiplicityBound G c : ℝ)
local notation "ε" => UniformParentCubicRealization.epsilon rank δ

def lowerAt (a : Family) : ℝ := MetricNestedBallSecondEstimate.lowerConstant (rank := rank)
  (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1) (center a) (radius a) (positive a)

def lowerConstant : ℝ := 3*N₀*(∑ a : Family,lowerAt G c u v a)

def remainder : ℝ := ∑ a : Family,MetricNestedBallSecondEstimate.remainder (rank := rank)
  (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1) (center a) (radius a) (positive a)

theorem lowerAt_nonneg (a : Family) : 0≤lowerAt G c u v a :=
  MetricNestedBallSecondEstimate.lowerConstant_nonneg (CompactBundleCover.centers a.1)
    (CompactBundleCover.patches a.1) (center a) (radius a) (positive a)

theorem lowerConstant_nonneg : 0≤lowerConstant G c u v :=
  mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun a _ => lowerAt_nonneg G c u v a))

theorem remainder_nonneg : 0≤remainder G c u v :=
  Finset.sum_nonneg (fun a _ => MetricNestedBallSecondEstimate.remainder_nonneg
    (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1) (center a) (radius a) (positive a))

variable (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "flow" => GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v
local notation "orbit" => GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV
local notation "E₁" => UniformParentLiteralCurvatureEnergy.firstLocal G c δ hδ u v orbitU orbitV
local notation "E₂" => UniformParentLiteralCurvatureEnergy.secondLocal G c δ hδ u v orbitU orbitV
local notation "Dφ" => UniformParentWeightedVelocityDissipation.dissipation G c δ hδ u v orbitU orbitV
local notation "Fq" => UniformParentJointSourceRealization.nativeCurvature G c δ hδ u v orbitU orbitV

def firstEnergy (k : Bool) : ℝ → ℝ :=
  GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV k
def secondEnergy (k : Bool) : ℝ → ℝ :=
  GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV k
def velocitySum (k : Bool) (t : ℝ) : ℝ := ∑ a : Family,
  MetricCurvatureSecondEstimate.velocityConstant (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1)*Dφ k a t
def reactionSum (k : Bool) (t : ℝ) : ℝ := ∑ a : Family,
  UniformParentCurvatureReactionThreshold.parentCoefficient G c a.1*‖Fq k a t‖^2*E₂ k a 1 t
def lowerSum (k : Bool) (t : ℝ) : ℝ := ∑ a : Family,
  lowerAt G c u v a*(E₁ k a 0 t+E₁ k a 1 t+E₁ k a 2 t)

theorem first_at (k : Bool) (t : ℝ) (ht : t∈Ioo 0 T) :
    firstEnergy G c u v hT orbitU orbitV k t=
      GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k
        ⟨t,ht.1.le,ht.2.le⟩ ht.1 := by
  simp only [firstEnergy,GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,dite_eq_left (show t∈Ioc 0 T from ⟨ht.1,ht.2.le⟩)]

theorem second_at (k : Bool) (t : ℝ) (ht : t∈Ioo 0 T) :
    secondEnergy G c u v hT orbitU orbitV k t=
      GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k
        ⟨t,ht.1.le,ht.2.le⟩ ht.1 := by
  simp only [secondEnergy,GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy,dite_eq_left (show t∈Ioc 0 T from ⟨ht.1,ht.2.le⟩)]

theorem energy_nonneg (k : Bool) (t : ℝ) :
    0≤firstEnergy G c u v hT orbitU orbitV k t ∧ 0≤secondEnergy G c u v hT orbitU orbitV k t :=
  GeometricAuxiliaryIntrinsicScalarTime.globalEnergy_nonneg G c δ hδ u v hT orbitU orbitV k t

theorem local_velocity_eq (k : Bool) (a : Family) (t : ℝ) :
    MetricNestedBallSecondEstimate.velocityEnergy (CompactBundleCover.centers a.1) (center a) (radius a)
      ((orbit k a.1).image t) (UniformParentNestedCutoff.phi G c δ hδ u v a)
      (JointSmoothCurvatureTimeVariation.velocity (orbit k a.1).image t)=Dφ k a t :=
  MetricNestedBallSecondEstimate.weighted_integral_eq_global _ _
    (UniformParentWeightedVelocityDissipation.phi_support G c δ hδ u v a)

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hT hJoint in
theorem local_second_le (k : Bool) (a : Family) (t : ℝ) (ht : t∈Ioo 0 T) :
    E₂ k a 0 t≤
      MetricCurvatureSecondEstimate.velocityConstant (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1)*Dφ k a t+
        UniformParentCurvatureReactionThreshold.parentCoefficient G c a.1*‖Fq k a t‖^2*E₂ k a 1 t+
          lowerAt G c u v a*(E₁ k a 0 t+E₁ k a 1 t+E₁ k a 2 t)+
            MetricNestedBallSecondEstimate.remainder (rank := rank) (CompactBundleCover.centers a.1)
              (CompactBundleCover.patches a.1) (center a) (radius a) (positive a) := by
  let o := orbit k a.1
  have hsmall := UniformParentWeightedVelocityDissipation.native_lt_parent G c δ hδ u v
    (UniformParentCurvatureReactionThreshold.delta_le_velocity G c) k a o.gauge.value.val o.gauge.value.property
    ⟨t,ht.1.le,ht.2.le⟩
  have hnorm := UniformParentCurvatureReactionThreshold.native_le_one G c u v k a
    o.gauge.value.val o.gauge.value.property ⟨t,ht.1.le,ht.2.le⟩
  have h := FixedRoughSmoothNestedBallSecondEstimate.source_nested_second_le G c a.1
    o.gauge.value.val o.gauge.derivative o.gauge.value.property (flow k) o.open_domain o.compact_within
    o.image (hJoint k a.1) o.gauge.weak_gradient
    (fun t ht => o.lie t ⟨ht.1,ht.2.le⟩) (fun t ht => o.equation t ⟨ht.1,ht.2.le⟩)
    (center a) (radius a) (positive a) (inside a) hT ht hsmall.le hnorm
  have hD := local_velocity_eq G c u v orbitU orbitV k a t
  dsimp only [o] at h
  dsimp only [UniformParentNestedCutoff.phi] at hD
  rw [hD] at h
  exact h

include hJoint in
theorem reaction_sum_le (k : Bool) (t : ℝ) (ht : t∈Ioo 0 T) :
    reactionSum G c u v orbitU orbitV k t≤(1/4)*secondEnergy G c u v hT orbitU orbitV k t := by
  have hb := (UniformParentLiteralCurvatureEnergy.second_bounds G c δ hδ u v hT orbitU orbitV hJoint
    k ⟨t,ht.1.le,ht.2.le⟩ ht).2 1
  rw [←second_at G c u v hT orbitU orbitV k t ht] at hb
  have hc (a : Family) : UniformParentCurvatureReactionThreshold.parentCoefficient G c a.1*‖Fq k a t‖^2≤
      UniformParentCurvatureReactionThreshold.coefficientSum G c*ε^2 := by
    have hq := pow_le_pow_left₀ (norm_nonneg _) (UniformParentJointSourceRealization.native_curvature_lt
      G c δ hδ u v orbitU orbitV k a ⟨t,ht.1.le,ht.2.le⟩).le 2
    exact (mul_le_mul_of_nonneg_left hq (UniformParentCurvatureReactionThreshold.parentCoefficient_nonneg G c a.1)).trans
      (mul_le_mul_of_nonneg_right (UniformParentCurvatureReactionThreshold.parentCoefficient_le G c a.1) (sq_nonneg ε))
  calc
    _ ≤ ∑ a : Family,(UniformParentCurvatureReactionThreshold.coefficientSum G c*ε^2)*E₂ k a 1 t :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hc a)
        (UniformParentLiteralCurvatureEnergy.local_nonneg G c δ hδ u v orbitU orbitV k a 1 t).2)
    _ = (UniformParentCurvatureReactionThreshold.coefficientSum G c*ε^2)*(∑ a : Family,E₂ k a 1 t) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (UniformParentCurvatureReactionThreshold.coefficientSum G c*ε^2)*
        (N₀*secondEnergy G c u v hT orbitU orbitV k t) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (UniformParentCurvatureReactionThreshold.coefficientSum_nonneg G c) (sq_nonneg ε))
    _ = (UniformParentCurvatureReactionThreshold.coefficientSum G c*ε^2*N₀)*
        secondEnergy G c u v hT orbitU orbitV k t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (UniformParentCurvatureReactionThreshold.global_coefficient_le G c)
      (energy_nonneg G c u v hT orbitU orbitV k t).2

include hJoint in
theorem lower_sum_le (k : Bool) (t : ℝ) (ht : t∈Ioo 0 T) :
    lowerSum G c u v orbitU orbitV k t≤lowerConstant G c u v*firstEnergy G c u v hT orbitU orbitV k t := by
  have hb := (UniformParentLiteralCurvatureEnergy.first_bounds G c δ hδ u v hT orbitU orbitV hJoint
    k ⟨t,ht.1.le,ht.2.le⟩ ht).2
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  rw [←first_at G c u v hT orbitU orbitV k t ht] at h0 h1 h2
  have hsum : (∑ a : Family,(E₁ k a 0 t+E₁ k a 1 t+E₁ k a 2 t))≤
      3*N₀*firstEnergy G c u v hT orbitU orbitV k t := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith only [h0,h1,h2]
  have hf (a : Family) : 0≤E₁ k a 0 t+E₁ k a 1 t+E₁ k a 2 t :=
    add_nonneg (add_nonneg (UniformParentLiteralCurvatureEnergy.local_nonneg G c δ hδ u v orbitU orbitV k a 0 t).1
      (UniformParentLiteralCurvatureEnergy.local_nonneg G c δ hδ u v orbitU orbitV k a 1 t).1)
        (UniformParentLiteralCurvatureEnergy.local_nonneg G c δ hδ u v orbitU orbitV k a 2 t).1
  have h := finite_weighted_sum_le (lowerAt G c u v) (fun a : Family => E₁ k a 0 t+E₁ k a 1 t+E₁ k a 2 t)
    (lowerAt_nonneg G c u v) hf
  exact h.trans ((mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg (fun a _ => lowerAt_nonneg G c u v a))).trans_eq
    (by unfold lowerConstant;ring))

include hJoint in
/-- Actual SAME-net global Hessian estimate with its reaction absorbed.
No local/global norm estimate or PDE comparison is a premise. -/
theorem global_second_le (k : Bool) (t : ℝ) (ht : t∈Ioo 0 T) :
    secondEnergy G c u v hT orbitU orbitV k t≤
      (4/3)*(velocitySum G c u v orbitU orbitV k t+
        lowerConstant G c u v*firstEnergy G c u v hT orbitU orbitV k t+remainder G c u v) := by
  have hb := (UniformParentLiteralCurvatureEnergy.second_bounds G c δ hδ u v hT orbitU orbitV hJoint
    k ⟨t,ht.1.le,ht.2.le⟩ ht).1
  rw [←second_at G c u v hT orbitU orbitV k t ht] at hb
  have hs := Finset.sum_le_sum (fun (a : Family) (_ : a∈Finset.univ) =>
    local_second_le G c u v hT orbitU orbitV hJoint k a t ht)
  have hsum : (∑ a : Family,E₂ k a 0 t)≤velocitySum G c u v orbitU orbitV k t+
      reactionSum G c u v orbitU orbitV k t+lowerSum G c u v orbitU orbitV k t+remainder G c u v := by
    simpa only [Finset.sum_add_distrib,velocitySum,reactionSum,lowerSum,remainder] using hs
  have hZ := hb.trans hsum
  have hQ := reaction_sum_le G c u v hT orbitU orbitV hJoint k t ht
  have hM := lower_sum_le G c u v hT orbitU orbitV hJoint k t ht
  nlinarith only [hZ,hQ,hM]

end
end YangMillsUniqueness.Geometry.UniformParentGlobalCurvatureEstimate
