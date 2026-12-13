import YangMillsUniqueness.Geometry.GeometricArbitraryBallCurvatureEnergy
import YangMillsUniqueness.Geometry.UniformParentWeightedCurvatureEstimate
import YangMillsUniqueness.Geometry.GeometricRelativeOverlapCoefficientTime
import YangMillsUniqueness.Geometry.GeometricCommonChartCriticalEstimate
import YangMillsUniqueness.Comparison.WeightedOverlap

/-! Weighted time classes for the genuine critical chart coefficient.
The native original-ball curvature term is the actual continuous physical
curvature path. Auxiliary and selected comparison families remain distinct. -/
namespace YangMillsUniqueness.Geometry.GeometricChartCriticalTimeIntegrable
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
  (k : Bool) (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
local notation "flow" => GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k

def originalCurvatureEnergy (t : ℝ) : ℝ :=
  ‖GeometricPhysicalBallPath.curvaturePath G c i hBU flow (projIcc 0 T hT.le t)‖^2

theorem originalCurvatureEnergy_continuous :
    Continuous (originalCurvatureEnergy G c u v hT k i hBU) :=
  ((GeometricPhysicalBallPath.curvaturePath G c i hBU flow).continuous.comp
    (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).norm.pow 2

theorem originalCurvatureEnergy_nonneg (t : ℝ) :
    0≤originalCurvatureEnergy G c u v hT k i hBU t := sq_nonneg _

theorem weighted_originalCurvatureEnergy_integrable (τ : ℝ) :
    IntegrableOn (fun t => t*originalCurvatureEnergy G c u v hT k i hBU t) (Icc 0 τ) volume :=
  (continuous_id.mul (originalCurvatureEnergy_continuous G c u v hT k i hBU)).integrableOn_Icc

section Local
variable {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU
    (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) hT P₀)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
      (GeometricPhysicalBallPath.connectionPath G c i hBU
        (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) t))
  (hr : 0<r) (w : C2ChartCoefficients.Window2)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hImage : w.toWindow.image⊆ball b r)

theorem node_curvature_norm_sq (t : Icc (0 : ℝ) T) :
    ‖(O.node t).connection.curvature‖^2=originalCurvatureEnergy G c u v hT k i hBU t := by
  rw [O.curvature t,TensorCurvatureTransfer.norm_conjugate]
  simp only [originalCurvatureEnergy,projIcc_of_mem hT.le t.property]

theorem coefficient_nonneg (t : ℝ) :
    0≤ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage t := by
  unfold ConstructedHigherCurvatureChartTime.energy
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem weighted_coefficient_stronglyMeasurable :
    StronglyMeasurable (fun t => t*ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage t) :=
  stronglyMeasurable_id.mul
    (ConstructedHigherCurvatureChartTime.energy_stronglyMeasurable O hpositive hr w hSmooth hImage)

local notation "s₀" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i
local notation "δ" => UniformParentCurvatureReactionThreshold.delta G c
local notation "hδ" => UniformParentCurvatureReactionThreshold.delta_pos G c
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV k
local notation "Z" => GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV k
local notation "A₁" => GeometricCommonChartCriticalEstimate.firstGlobalConstant (rank := rank) s₀ r
local notation "A₂" => GeometricCommonChartCriticalEstimate.secondGlobalConstant s₀
local notation "A₀" => GeometricCommonChartCriticalEstimate.nativeConstant (rank := rank) s₀ r
local notation "Cw" => ConstructedHigherCurvatureChartTime.chartConstant (rank := rank) w
local notation "EF" => originalCurvatureEnergy G c u v hT k i hBU

def weightedMajorant (t : ℝ) : ℝ := Cw*(A₁*(t*Y t)+A₂*(t*Z t)+A₀*(t*EF t))

include hJoint in
theorem weighted_majorant_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (weightedMajorant G c u v hT orbitU orbitV k i hBU w) (Icc 0 τ) volume :=
  ((((UniformParentWeightedCurvatureEstimate.weighted_first_integrable G c u v hT orbitU orbitV k hτT.le).const_mul A₁).add
    ((UniformParentWeightedCurvatureEstimate.weighted_second_integrable G c u v hT orbitU orbitV hJoint k hτ0 hτT).const_mul A₂)).add
    ((weighted_originalCurvatureEnergy_integrable G c u v hT k i hBU τ).const_mul A₀)).const_mul Cw

theorem weighted_coefficient_le_ae {τ : ℝ} (hτT : τ<T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      t*ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage t≤
        weightedMajorant G c u v hT orbitU orbitV k i hBU w t := by
  filter_upwards [UniformParentWeightedCurvatureEstimate.ae_mem_positive_prefix τ] with t ht
  let t₀ : Icc (0 : ℝ) T := ⟨t,ht.1.le,(ht.2.trans hτT).le⟩
  have he := GeometricCommonChartCriticalEstimate.energy_le_global_of_orbits G c δ hδ u v hT
    orbitU orbitV k i hBU O hpositive hr w hSmooth hImage t₀ ht.1
  rw [node_curvature_norm_sq G c u v hT k i hBU O t₀] at he
  have hh := mul_le_mul_of_nonneg_left he ht.1.le
  unfold weightedMajorant
  convert hh using 1
  ring

include hJoint in
theorem weighted_coefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage t)
      (Icc 0 τ) volume := by
  apply (weighted_majorant_integrable G c u v hT orbitU orbitV hJoint k i hBU w hτ0 hτT).mono'
    (weighted_coefficient_stronglyMeasurable G c u v hT k i hBU O hpositive hr w hSmooth hImage).aestronglyMeasurable
  filter_upwards [weighted_coefficient_le_ae G c u v hT orbitU orbitV k i hBU O hpositive hr w hSmooth hImage hτT,
    ae_restrict_mem measurableSet_Icc] with t hb ht
  change ‖t*ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage t‖≤_
  rwa [Real.norm_of_nonneg (mul_nonneg ht.1
    (coefficient_nonneg G c u v hT k i hBU O hpositive hr w hSmooth hImage t))]

include hJoint in
theorem weighted_coefficient_prefix_le {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    (∫ t in Icc 0 τ,t*ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage t)≤
      ∫ t in Icc 0 τ,weightedMajorant G c u v hT orbitU orbitV k i hBU w t :=
  integral_mono_ae
    (weighted_coefficient_integrable G c u v hT orbitU orbitV hJoint k i hBU O hpositive hr w hSmooth hImage hτ0 hτT)
    (weighted_majorant_integrable G c u v hT orbitU orbitV hJoint k i hBU w hτ0 hτT)
    (weighted_coefficient_le_ae G c u v hT orbitU orbitV k i hBU O hpositive hr w hSmooth hImage hτT)

include hJoint in
theorem exists_small_weighted_prefix {τ C : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (hC : 0≤C) :
    ∃ σ : ℝ,0<σ ∧ σ≤τ ∧ ∀ t∈Icc 0 σ,
      C*(∫ q in Icc 0 t,q*ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage q)≤1/2 :=
  Comparison.exists_uniform_small_weighted_mass hτ0 hC
    (fun t _ => coefficient_nonneg G c u v hT k i hBU O hpositive hr w hSmooth hImage t)
    (weighted_coefficient_integrable G c u v hT orbitU orbitV hJoint k i hBU O hpositive hr w hSmooth hImage hτ0 hτT)

end Local

section Selected
variable (cap : Index G c → ℝ) (hcap : ∀ i,0<cap i)
local notation "J" => GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV
local notation "D" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV

def selectedOutput (a : J) :
    GeometricBallTemporalCoulomb.Output G c (D a).ball.index (D a).ball.inside
      (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) hT (D a).pair.initial :=
  match k with
  | false => (D a).pair.left
  | true => (D a).pair.right

theorem selectedPositive (a : J) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G
      (chartAt Domain (CompactBundleCover.centers (D a).ball.index) a.val)
      (GeometricPhysicalBallPath.connectionPath G c (D a).ball.index (D a).ball.inside
        (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) t) :=
  GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c u v orbitU orbitV k
    (D a).ball.index (D a).ball.inside t ht

/-- The literal common inner window used by this selected Hodge datum. -/
def selectedWindow (a : J) : C2ChartCoefficients.Window2 :=
  NormalizedChartTransitionWindow.window
    (ConstructedCommonHodgeWindow.inner (D a).pair.left (D a).pair.right (D a).datum (1/64 : ℝ))

theorem selectedWindow_smooth (a : J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (selectedWindow G c u v hT orbitU orbitV cap hcap a).chart
      (selectedWindow G c u v hT orbitU orbitV cap hcap a).chart.source :=
  NormalizedChartTransitionWindow.window_smooth _

theorem selectedWindow_image (a : J) :
    (selectedWindow G c u v hT orbitU orbitV cap hcap a).toWindow.image⊆
      ball (chartAt Domain (CompactBundleCover.centers (D a).ball.index) a.val) (D a).ball.radius :=
  NormalizedChartTransitionWindow.window_image _

/-- This is a literal finite sum on the selected comparison windows.
It is not asserted to be the unassembled global coupled coefficient. -/
def selectedLocalCoefficient (a : J) (t : ℝ) : ℝ :=
  ConstructedHigherCurvatureChartTime.energy
    (selectedOutput G c u v hT orbitU orbitV k cap hcap a)
    (selectedPositive G c u v hT orbitU orbitV k cap hcap a) (D a).ball.positive
    (selectedWindow G c u v hT orbitU orbitV cap hcap a)
    (selectedWindow_smooth G c u v hT orbitU orbitV cap hcap a)
    (selectedWindow_image G c u v hT orbitU orbitV cap hcap a) t

def selectedChartCoefficient (t : ℝ) : ℝ := ∑ a : J,
  selectedLocalCoefficient G c u v hT orbitU orbitV k cap hcap a t

theorem selectedChartCoefficient_nonneg (t : ℝ) :
    0≤selectedChartCoefficient G c u v hT orbitU orbitV k cap hcap t := by
  apply Finset.sum_nonneg
  intro a _
  exact coefficient_nonneg G c u v hT k (D a).ball.index (D a).ball.inside
    (selectedOutput G c u v hT orbitU orbitV k cap hcap a)
    (selectedPositive G c u v hT orbitU orbitV k cap hcap a) (D a).ball.positive
    (selectedWindow G c u v hT orbitU orbitV cap hcap a)
    (selectedWindow_smooth G c u v hT orbitU orbitV cap hcap a)
    (selectedWindow_image G c u v hT orbitU orbitV cap hcap a) t

theorem selectedChartCoefficient_stronglyMeasurable :
    StronglyMeasurable (selectedChartCoefficient G c u v hT orbitU orbitV k cap hcap) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro a _
  exact ConstructedHigherCurvatureChartTime.energy_stronglyMeasurable _ _ _ _ _ _

/-- A positive radius floor of this actual selected finite family.
It depends on the selected data and is not a uniform manuscript constant. -/
theorem selected_exists_common_lower_radius : ∃ r₀ : ℝ,0<r₀ ∧ ∀ a : J,r₀≤(D a).ball.radius := by
  obtain ⟨a,_ha⟩ := GeometricFiniteTemporalCutoffCover.covers G c u v hT cap hcap orbitU orbitV
    (Classical.choice (inferInstance : Nonempty M))
  have hne : (Finset.univ : Finset J).Nonempty := ⟨a,Finset.mem_univ a⟩
  let r₀ := Finset.univ.inf' hne (fun a : J => (D a).ball.radius)
  refine ⟨r₀,?_,?_⟩
  · exact (Finset.lt_inf'_iff hne).mpr (fun a _ => (D a).ball.positive)
  · intro a
    exact Finset.inf'_le _ (Finset.mem_univ a)

def selectedWeightedMajorant (t : ℝ) : ℝ := ∑ a : J,
  weightedMajorant G c u v hT orbitU orbitV k (D a).ball.index (D a).ball.inside
    (selectedWindow G c u v hT orbitU orbitV cap hcap a) t

include hJoint in
theorem selected_weighted_majorant_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (selectedWeightedMajorant G c u v hT orbitU orbitV k cap hcap) (Icc 0 τ) volume :=
  integrable_finsetSum Finset.univ (fun a _ =>
    weighted_majorant_integrable G c u v hT orbitU orbitV hJoint k (D a).ball.index (D a).ball.inside
      (selectedWindow G c u v hT orbitU orbitV cap hcap a) hτ0 hτT)

theorem selected_weighted_coefficient_le_ae {τ : ℝ} (hτT : τ<T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      t*selectedChartCoefficient G c u v hT orbitU orbitV k cap hcap t≤
        selectedWeightedMajorant G c u v hT orbitU orbitV k cap hcap t := by
  filter_upwards [ae_all_iff.mpr (fun a : J =>
    weighted_coefficient_le_ae G c u v hT orbitU orbitV k (D a).ball.index (D a).ball.inside
      (selectedOutput G c u v hT orbitU orbitV k cap hcap a)
      (selectedPositive G c u v hT orbitU orbitV k cap hcap a) (D a).ball.positive
      (selectedWindow G c u v hT orbitU orbitV cap hcap a)
      (selectedWindow_smooth G c u v hT orbitU orbitV cap hcap a)
      (selectedWindow_image G c u v hT orbitU orbitV cap hcap a) hτT)] with t ht
  unfold selectedChartCoefficient selectedWeightedMajorant
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun a _ => ht a)

include hJoint in
theorem selected_weighted_coefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*selectedChartCoefficient G c u v hT orbitU orbitV k cap hcap t)
      (Icc 0 τ) volume := by
  have hi : IntegrableOn (fun t => ∑ a : J,
      t*selectedLocalCoefficient G c u v hT orbitU orbitV k cap hcap a t) (Icc 0 τ) volume :=
    integrable_finsetSum Finset.univ (fun a _ =>
      weighted_coefficient_integrable G c u v hT orbitU orbitV hJoint k (D a).ball.index (D a).ball.inside
        (selectedOutput G c u v hT orbitU orbitV k cap hcap a)
        (selectedPositive G c u v hT orbitU orbitV k cap hcap a) (D a).ball.positive
        (selectedWindow G c u v hT orbitU orbitV cap hcap a)
        (selectedWindow_smooth G c u v hT orbitU orbitV cap hcap a)
        (selectedWindow_image G c u v hT orbitU orbitV cap hcap a) hτ0 hτT)
  exact hi.congr (Eventually.of_forall (fun t => by simp only [selectedChartCoefficient,Finset.mul_sum]))

include hJoint in
theorem selected_weighted_coefficient_prefix_le {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    (∫ t in Icc 0 τ,t*selectedChartCoefficient G c u v hT orbitU orbitV k cap hcap t)≤
      ∫ t in Icc 0 τ,selectedWeightedMajorant G c u v hT orbitU orbitV k cap hcap t :=
  integral_mono_ae
    (selected_weighted_coefficient_integrable G c u v hT orbitU orbitV hJoint k cap hcap hτ0 hτT)
    (selected_weighted_majorant_integrable G c u v hT orbitU orbitV hJoint k cap hcap hτ0 hτT)
    (selected_weighted_coefficient_le_ae G c u v hT orbitU orbitV k cap hcap hτT)

include hJoint in
theorem selected_exists_small_weighted_prefix {τ C : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (hC : 0≤C) :
    ∃ σ : ℝ,0<σ ∧ σ≤τ ∧ ∀ t∈Icc 0 σ,
      C*(∫ q in Icc 0 t,q*selectedChartCoefficient G c u v hT orbitU orbitV k cap hcap q)≤1/2 :=
  Comparison.exists_uniform_small_weighted_mass hτ0 hC
    (fun t _ => selectedChartCoefficient_nonneg G c u v hT orbitU orbitV k cap hcap t)
    (selected_weighted_coefficient_integrable G c u v hT orbitU orbitV hJoint k cap hcap hτ0 hτT)

end Selected

section LiteralOverlap
variable (f : Fin 2 → Model.StruweTemporalSolution (setting G c) z T)
  (orbitF : ∀ a : Fin 2,∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c (f a) i)
  (hJointF : UniformParentJointSourceRealization.Joint G c (f 0) (f 1) (orbitF 0) (orbitF 1))
  {iL iR : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c iL iR)
  (y : Domain) {bL bR : Domain} {rL rR : ℝ}
  (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) iL).U)
  {PL : DiscreteRelativeGenerator.Node G bL rL}
  (UL : ∀ a : Fin 2,GeometricBallTemporalCoulomb.Output G c iL hBL (f a) hT PL)
  (hpL : ∀ a : Fin 2,∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c iL hBL (f a) t))
  (hrL : 0<rL)

include orbitF hJointF in
theorem literal_overlap_weighted_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (GeometricRelativeOverlapCoefficientTime.weightedCoefficient G c o y d hBL f UL hpL hrL)
      (Icc 0 τ) volume :=
  weighted_coefficient_integrable G c (f 0) (f 1) hT (orbitF 0) (orbitF 1) hJointF true iL hBL
    (UL 1) (hpL 1) hrL
    (BundleOverlapWeakH1.leftWindow2 (BundleOverlapBallRefinement.window o y bL bR rL rR d))
    (GeometricCovariantCurvatureOverlap.leftSmooth G c o y d)
    (BundleOverlapBallRefinement.left_image o y bL bR rL rR d) hτ0 hτT

include orbitF hJointF in
theorem literal_overlap_exists_small_weighted_prefix {τ C : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (hC : 0≤C) :
    ∃ σ : ℝ,0<σ ∧ σ≤τ ∧ ∀ t∈Icc 0 σ,
      C*(∫ q in Icc 0 t,GeometricRelativeOverlapCoefficientTime.weightedCoefficient G c o y d hBL f UL hpL hrL q)≤1/2 :=
  Comparison.exists_uniform_small_weighted_mass hτ0 hC
    (fun t _ => GeometricRelativeOverlapCoefficientTime.coefficient_nonneg G c o y d hBL f UL hpL hrL t)
    (literal_overlap_weighted_integrable G c hT f orbitF hJointF o y d hBL UL hpL hrL hτ0 hτT)

end LiteralOverlap

end
end YangMillsUniqueness.Geometry.GeometricChartCriticalTimeIntegrable
