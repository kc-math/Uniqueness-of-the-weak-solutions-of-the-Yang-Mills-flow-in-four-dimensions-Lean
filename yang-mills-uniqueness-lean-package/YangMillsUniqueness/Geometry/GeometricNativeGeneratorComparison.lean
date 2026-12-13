import YangMillsUniqueness.Geometry.GeometricNativeRelativeDerivativePiece
import YangMillsUniqueness.Geometry.GeometricFiniteHodgeEnergy

/-! Literal generator/relative-derivative matching, and the actual finite
selected generator-gradient comparison. All64 ordered slots and the full
original-ball curvature errors remain. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeGeneratorComparison
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section ActualOutputs
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  (hU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU v t)) (hr : 0<r)

/-- The literal sixteen full coefficient norms already contain all64
ordered derivative components, with no half or symmetry factor. -/
theorem relativeEnergy_eq_native (t : ℝ) :
    GeometricGeneratorCurvatureComparison.relativeEnergy G c i hBU u v U V hU hV hr t=
      ‖ConstructedRelativeDerivativeImageInverse.nativeDerivative U V hU hV hr t‖^2 := by
  simpa only [GeometricGeneratorCurvatureComparison.relativeEnergy,
    GeometricGeneratorCurvatureComparison.Pair,Fintype.sum_prod_type] using
    (ConstructedRelativeDerivativeImageInverse.norm_nativeDerivative_sq U V hU hV hr t).symm

omit hU hV hr in
theorem nativeCurvatureEnergy_eq (t : ℝ) :
    GeometricGeneratorCurvatureComparison.nativeCurvatureEnergy G c i hBU u v U V t=
      ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖^2 := rfl

theorem generator_gradient_le_native_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2≤
      GeometricGeneratorCurvatureComparison.generatorConstant G c i hBU*
        ‖ConstructedRelativeDerivativeImageInverse.nativeDerivative U V hU hV hr t‖^2+
      GeometricGeneratorCurvatureComparison.generatorCoefficient G c i hBU v V hV hr t*
        ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖^2 := by
  filter_upwards [GeometricGeneratorCurvatureComparison.generator_gradient_energy_le_ae_closed
    G c i hBU u v U V hU hV hr] with t ht
  simpa only [relativeEnergy_eq_native G c i hBU u v U V hU hV hr t,
    nativeCurvatureEnergy_eq G c i hBU u v U V t] using ht

/-- The leading constant is the fixed finite canonical-parent sum,
already chosen before adaptive balls/cutoffs or flow outputs. -/
theorem generator_gradient_le_parent_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2≤
      GeometricFiniteHodgeEnergy.parentGeneratorSum G c*
        ‖ConstructedRelativeDerivativeImageInverse.nativeDerivative U V hU hV hr t‖^2+
      GeometricGeneratorCurvatureComparison.generatorCoefficient G c i hBU v V hV hr t*
        ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖^2 := by
  have hc : GeometricGeneratorCurvatureComparison.generatorConstant G c i hBU≤
      GeometricFiniteHodgeEnergy.parentGeneratorSum G c := by
    rw [GeometricFiniteHodgeEnergy.generatorConstant_eq_parent]
    exact GeometricFiniteHodgeEnergy.parentGeneratorConstant_le_sum G c i
  filter_upwards [generator_gradient_le_native_ae G c i hBU u v U V hU hV hr] with t ht
  exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) _)
end ActualOutputs

section PointData
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
local notation "hpU" => GeometricPointDataRelativeDerivativeDissipation.positiveU G c u v hT cap D orbitU orbitV
local notation "hpV" => GeometricPointDataRelativeDerivativeDissipation.positiveV G c u v hT cap D orbitU orbitV
local notation "native" => GeometricNativeRelativeDerivativePiece.nativeDerivative G c u v hT cap orbitU orbitV D
local notation "difference" => ConstructedGeneratorDifferenceFields.curvatureDifference D.pair.left D.pair.right

def coefficient (t : ℝ) : ℝ := GeometricGeneratorCurvatureComparison.generatorCoefficient G c
  D.ball.index D.ball.inside v D.pair.right hpV D.ball.positive t

theorem coefficient_nonneg (t : ℝ) : 0≤coefficient G c u v hT cap orbitU orbitV D t :=
  GeometricGeneratorCurvatureComparison.generatorCoefficient_nonneg G c D.ball.index D.ball.inside
    v D.pair.right hpV D.ball.positive t

theorem coefficient_stronglyMeasurable : StronglyMeasurable (coefficient G c u v hT cap orbitU orbitV D) :=
  GeometricGeneratorCurvatureComparison.generatorCoefficient_stronglyMeasurable G c D.ball.index D.ball.inside
    v D.pair.right hpV D.ball.positive

theorem pointData_relativeEnergy_eq (t : ℝ) :
    GeometricGeneratorCurvatureComparison.relativeEnergy G c D.ball.index D.ball.inside u v
      D.pair.left D.pair.right hpU hpV D.ball.positive t=‖native t‖^2 :=
  relativeEnergy_eq_native G c D.ball.index D.ball.inside u v D.pair.left D.pair.right hpU hpV D.ball.positive t

theorem pointData_gradient_le_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ‖ConstructedGeneratorDifferenceFields.gradient D.pair.left D.pair.right t‖^2≤
      GeometricFiniteHodgeEnergy.parentGeneratorSum G c*‖native t‖^2+
        coefficient G c u v hT cap orbitU orbitV D t*‖difference t‖^2 :=
  generator_gradient_le_parent_ae G c D.ball.index D.ball.inside u v D.pair.left D.pair.right
    hpU hpV D.ball.positive

variable (hcap : ∀ i,0<cap i)
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV

def selectedNativeEnergy (t : ℝ) : ℝ := ∑ a : J,
  ‖GeometricNativeRelativeDerivativePiece.nativeDerivative G c u v hT cap orbitU orbitV (selected a) t‖^2

def selectedCurvatureError (t : ℝ) : ℝ := ∑ a : J,
  coefficient G c u v hT cap orbitU orbitV (selected a) t*
    ‖ConstructedGeneratorDifferenceFields.curvatureDifference (selected a).pair.left (selected a).pair.right t‖^2

/-- Literal SAME selectedGradientSum; the genuine parent-only leading
constant needs no adaptive-family cardinality or new smallness choice. -/
theorem selected_gradient_le_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    GeometricFiniteHodgeEnergy.selectedGradientSum G c u v hT cap orbitU orbitV hcap t≤
      GeometricFiniteHodgeEnergy.parentGeneratorSum G c*
        selectedNativeEnergy G c u v hT cap orbitU orbitV hcap t+
      selectedCurvatureError G c u v hT cap orbitU orbitV hcap t := by
  filter_upwards [ae_all_iff.mpr (fun a : J=>
    pointData_gradient_le_ae G c u v hT cap orbitU orbitV (selected a))] with t ht
  have hs := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset J))=>ht a)
  simpa only [GeometricFiniteHodgeEnergy.selectedGradientSum,GeometricFiniteHodgeEnergy.gradientSum,
    GeometricFiniteHodgeEnergy.gradientEnergy,selectedNativeEnergy,selectedCurvatureError,
    Finset.sum_add_distrib,←Finset.mul_sum] using hs
end PointData

end
end YangMillsUniqueness.Geometry.GeometricNativeGeneratorComparison
