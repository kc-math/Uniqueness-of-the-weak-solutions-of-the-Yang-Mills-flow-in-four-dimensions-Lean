import YangMillsUniqueness.Analysis.ConstructedCurvatureGradientFields
import YangMillsUniqueness.Geometry.GeometricTemporalCurvatureContinuity

/-! The retained fixed proper smooth orbit derives actual spatial
curvature derivatives of the same geometric temporal Coulomb output.
The ordinary gradients, critical curvature values and coordinate gauge
covariant gradients are strongly measurable, with literal positive-time
identities and zero extension. Time L2 derivative estimates and intrinsic
metric/Christoffel identifications are separate remaining obligations. -/

namespace YangMillsUniqueness.Geometry.GeometricPositiveCurvatureRegularity
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open GeometricTemporalBallFields
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {W : Set Domain} (hW : IsOpen W) (hKW : (CompactBundleCover.patches i).K⊆W)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ t∈Ioc 0 T,∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) W)
  (hLie : ∀ t∈Ioc 0 T,∀ x∈W,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioc 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      SmoothConnectionGauge.valueField (B t))
local notation "μ" => domainMeasure (ball b r)

include hw hG hW hKW hB hLie hImage in
theorem positive_representatives : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
      (GeometricPhysicalBallPath.connectionPath G c i hBU u t) :=
  GeometricPhysicalBallSmoothOrbit.positive_representative G c i hBU u S D hw hG hW hKW B hB hLie hImage

def gradient (hr : 0<r) (j k : Fin 4) : ℝ → Lp (CoefficientFiber rank) 2 μ :=
  ConstructedCurvatureGradientFields.gradient O
    (positive_representatives G c i hBU u S D hw hG hW hKW B hB hLie hImage) hr j k

def critical (hr : 0<r) (j k : Fin 4) : ℝ → Lp (MatrixFiber rank) 4 μ :=
  ConstructedCurvatureGradientFields.critical O
    (positive_representatives G c i hBU u S D hw hG hW hKW B hB hLie hImage) hr j k

def covariant (hr : 0<r) (j k : Fin 4) : ℝ → Lp (CoefficientFiber rank) 2 μ :=
  ConstructedCurvatureGradientFields.covariant O
    (positive_representatives G c i hBU u S D hw hG hW hKW B hB hLie hImage) hr j k

theorem gradient_stronglyMeasurable (hr : 0<r) (j k : Fin 4) :
    StronglyMeasurable (gradient G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k) :=
  ConstructedCurvatureGradientFields.gradient_stronglyMeasurable _ _ _ _ _

theorem critical_stronglyMeasurable (hr : 0<r) (j k : Fin 4) :
    StronglyMeasurable (critical G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k) :=
  ConstructedCurvatureGradientFields.critical_stronglyMeasurable _ _ _ _ _

theorem covariant_stronglyMeasurable (hr : 0<r) (j k : Fin 4) :
    StronglyMeasurable (covariant G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k) :=
  ConstructedCurvatureGradientFields.covariant_stronglyMeasurable _ _ _ _ _

theorem gradient_at (hr : 0<r) {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    WeakGradient (ball b r) (fun x => GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x j k)
      (gradient G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k t) :=
  SmoothWeakGradient.weakGradient_congr (ConstructedCurvatureGradientFields.gradient_at O
    (positive_representatives G c i hBU u S D hw hG hW hKW B hB hLie hImage) hr ht j k)
    (ConstructedPositiveCurvatureRegularity.component_ae O j k t) (EventuallyEq.refl _ _)

theorem critical_at (hr : 0<r) {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    critical G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k t
      =ᵐ[μ] fun x => GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x j k :=
  (ConstructedCurvatureGradientFields.critical_at O
    (positive_representatives G c i hBU u S D hw hG hW hKW B hB hLie hImage) hr ht j k).trans
    (ConstructedPositiveCurvatureRegularity.component_ae O j k t)

theorem covariant_at (hr : 0<r) {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (ball b r) (nodeAt G c i hBU u O t).connection.two
      (fun x => GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x j k)
      (covariant G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k t) :=
  (ConstructedCurvatureGradientFields.has_covariant_gradient O
    (positive_representatives G c i hBU u S D hw hG hW hKW B hB hLie hImage) hr ht j k).congr
    (EventuallyEq.refl _ _) (ConstructedPositiveCurvatureRegularity.component_ae O j k t) (EventuallyEq.refl _ _)

theorem zero_outside (hr : 0<r) {t : ℝ} (ht : t∉Ioc 0 T) (j k : Fin 4) :
    gradient G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k t=0 ∧
    critical G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k t=0 ∧
    covariant G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k t=0 :=
  ⟨ConstructedCurvatureGradientFields.gradient_zero _ _ _ ht _ _,
    ConstructedCurvatureGradientFields.critical_zero _ _ _ ht _ _,
    ConstructedCurvatureGradientFields.covariant_zero _ _ _ ht _ _⟩

include hw hG hW hKW hB hLie hImage in
theorem exists_curvature_fields (hr : 0<r) (j k : Fin 4) :
    ∃ (E C : ℝ → Lp (CoefficientFiber rank) 2 μ) (F₄ : ℝ → Lp (MatrixFiber rank) 4 μ),
      StronglyMeasurable E ∧ StronglyMeasurable C ∧ StronglyMeasurable F₄ ∧
      ∀ t∈Ioc 0 T,WeakGradient (ball b r)
        (fun x => GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x j k) (E t) ∧
      WeakCovariantGauge.HasCovariantGradient (ball b r) (nodeAt G c i hBU u O t).connection.two
        (fun x => GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x j k) (C t) ∧
      F₄ t =ᵐ[μ] fun x => GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x j k := by
  refine ⟨gradient G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k,
    covariant G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k,
    critical G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k,
    gradient_stronglyMeasurable G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k,
    covariant_stronglyMeasurable G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k,
    critical_stronglyMeasurable G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr j k,?_⟩
  intro t ht
  exact ⟨gradient_at G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr ht j k,
    covariant_at G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr ht j k,
    critical_at G c i hBU u O S D hw hG hW hKW B hB hLie hImage hr ht j k⟩

end
end YangMillsUniqueness.Geometry.GeometricPositiveCurvatureRegularity
