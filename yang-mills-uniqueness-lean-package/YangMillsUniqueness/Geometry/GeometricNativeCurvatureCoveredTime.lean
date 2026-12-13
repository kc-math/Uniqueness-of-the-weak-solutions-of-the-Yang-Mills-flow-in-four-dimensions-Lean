import YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredEnergy

/-! The actual whole-native curvature bound, including time zero, and
its integrated bound with the literal native overlap sources retained. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredTime
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "C" => GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV D
local notation "E" => GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap
local notation "error" => GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV D

def nativeEnergy (t : ℝ) : ℝ := ‖ConstructedGeneratorDifferenceFields.curvatureDifference D.pair.left D.pair.right t‖^2

theorem nativeEnergy_continuous : Continuous (nativeEnergy G c u v hT cap D) :=
  (GeometricCurvatureTestTimeEvolution.continuous_difference G c D.ball.index D.ball.inside
    u v D.pair.left D.pair.right).norm.pow 2

theorem nativeEnergy_initial : nativeEnergy G c u v hT cap D 0=0 := by
  have he := GeometricCurvatureTestTimeEvolution.difference_initial G c D.ball.index D.ball.inside
    u v D.pair.left D.pair.right D.ball.positive
  change ConstructedGeneratorDifferenceFields.curvatureDifference D.pair.left D.pair.right 0=0 at he
  rw [nativeEnergy,he,norm_zero,zero_pow (by decide : 2≠0)]

theorem nativeEnergy_le {t : ℝ} (ht : t∈Icc 0 T) : nativeEnergy G c u v hT cap D t≤C*E t+error t := by
  by_cases ht0 : t=0
  · subst t
    rw [nativeEnergy_initial]
    exact add_nonneg (mul_nonneg (GeometricNativeCurvatureCoveredEnergy.constant_nonneg G c u v hT cap hcap orbitU orbitV D)
      (GeometricFiniteHodgeEnergy.energy_nonneg G c u v hT cap (Subtype.val : J→M) selected 0))
      (GeometricNativeCurvatureCoveredEnergy.error_nonneg G c u v hT cap hcap orbitU orbitV D 0)
  · exact GeometricNativeCurvatureCoveredEnergy.native_energy_le_selected G c u v hT cap hcap orbitU orbitV D
      ⟨t,ht⟩ (lt_of_le_of_ne ht.1 (Ne.symm ht0))

variable (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "UL" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected j)
local notation "UR" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap D
local notation "OF" => GeometricPointDataWeightedEnergy.orbits G c u v orbitU orbitV

def overlapBudget (t : ℝ) : ℝ :=
  64*GeometricNativeCurvatureCoveredEnergy.inverseWeight G c u v hT cap hcap orbitU orbitV D j hne*
    (∫ s in Icc 0 t,GeometricOpenOverlapTime.source G c o (selected j).ball.inside D.ball.inside flow UL UR s)*
      (∫ s in Icc 0 t,s*GeometricWeightedCurvatureOverlapTime.curvatureCoefficient G c o
        (selected j).ball.inside hwL flow UL OF (selected j).ball.positive s)

def pieceBudget (t : ℝ) : ℝ :=
  if h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty
  then overlapBudget G c u v hT cap hcap orbitU orbitV D j h t else 0

theorem pieceError_integral_le {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,GeometricNativeCurvatureCoveredEnergy.pieceError G c u v hT cap hcap orbitU orbitV D j s)≤
      pieceBudget G c u v hT cap hcap orbitU orbitV D j t := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty
  · simp only [GeometricNativeCurvatureCoveredEnergy.pieceError,pieceBudget,dite_eq_left h]
    rw [integral_const_mul]
    have he := GeometricPointDataWeightedEnergy.valueError_integral_le G c u v hT cap (selected j) D
      (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j h)
      (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j h)
      (GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j h)
      orbitU orbitV hτ ht
    exact (mul_le_mul_of_nonneg_left he
      (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV D j h)).trans_eq
        (by dsimp only [overlapBudget];ring)
  · simp only [GeometricNativeCurvatureCoveredEnergy.pieceError,pieceBudget,dite_eq_right h,integral_zero,le_refl]

def budget (t : ℝ) : ℝ := ∑ k : J,pieceBudget G c u v hT cap hcap orbitU orbitV D k t

theorem error_integral_le {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,error s)≤budget G c u v hT cap hcap orbitU orbitV D t := by
  change (∫ s in Icc 0 t,∑ k : J,GeometricNativeCurvatureCoveredEnergy.pieceError G c u v hT cap hcap orbitU orbitV D k s)≤_
  rw [integral_finsetSum Finset.univ
    (fun k _=>GeometricNativeCurvatureCoveredEnergy.pieceError_integrable G c u v hT cap hcap orbitU orbitV D k hτ ht)]
  exact Finset.sum_le_sum (fun k _=>pieceError_integral_le G c u v hT cap hcap orbitU orbitV D k hτ ht)

theorem nativeEnergy_integral_le {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,nativeEnergy G c u v hT cap D s)≤
      C*(∫ s in Icc 0 t,E s)+budget G c u v hT cap hcap orbitU orbitV D t := by
  have hE : IntegrableOn E (Icc 0 t) volume :=
    (GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap (Subtype.val : J→M) selected).integrableOn_Icc
  have herr := GeometricNativeCurvatureCoveredEnergy.error_integrable G c u v hT cap hcap orbitU orbitV D hτ ht
  have hbound := integral_mono_ae (nativeEnergy_continuous G c u v hT cap D).integrableOn_Icc ((hE.const_mul C).add herr)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact nativeEnergy_le G c u v hT cap hcap orbitU orbitV D ⟨hs.1,hs.2.trans (ht.2.trans hτ.2)⟩)
  change (∫ s in Icc 0 t,nativeEnergy G c u v hT cap D s)≤(∫ s in Icc 0 t,C*E s+error s) at hbound
  rw [integral_add (hE.const_mul C) herr,integral_const_mul] at hbound
  exact hbound.trans (add_le_add_right (error_integral_le G c u v hT cap hcap orbitU orbitV D hτ ht) _)

end
end YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredTime
