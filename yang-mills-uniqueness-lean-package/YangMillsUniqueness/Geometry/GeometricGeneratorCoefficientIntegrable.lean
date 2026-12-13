import YangMillsUniqueness.Geometry.GeometricNativeGeneratorComparison
import YangMillsUniqueness.Geometry.GeometricCurvatureCriticalTime

/-! Genuine L1 of the literal generator comparison coefficient, from
actual curvature-critical classes and the temporal generator class. -/
namespace YangMillsUniqueness.Geometry.GeometricGeneratorCoefficientIntegrable
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem integrable_component {A : Type*} [Fintype A] (f : A→ℝ→ℝ)
    (hf : ∀ a,StronglyMeasurable (f a)) (hn : ∀ a t,0≤f a t)
    {s : Set ℝ} (hs : IntegrableOn (fun t=>∑ a : A,f a t) s volume) (a : A) :
    IntegrableOn (f a) s volume := by
  apply hs.mono' (hf a).aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (hn a t)]
  exact Finset.single_le_sum (fun j _=>hn j t) (Finset.mem_univ a)

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  {P₀ : DiscreteRelativeGenerator.Node G b r}
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  (hpV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU v t)) (hr : 0<r)

include u orbitU orbitV

theorem critical_component_integrable (a k : Fin 4) : IntegrableOn
    (fun t : ℝ=>‖ConstructedCurvatureGradientFields.critical V hpV hr a k t‖^2) (Icc 0 T) volume := by
  exact integrable_component
    (fun (j : Fin 4×Fin 4) (t : ℝ)=>‖ConstructedCurvatureGradientFields.critical V hpV hr j.1 j.2 t‖^2)
    (fun j=>(ConstructedCurvatureGradientFields.critical_stronglyMeasurable V hpV hr j.1 j.2).norm.pow 2)
    (fun _ _=>sq_nonneg _)
    (GeometricCurvatureCriticalTime.native_energy_integrable G c u v hT orbitU orbitV true i hBU V hpV hr) (a,k)

theorem linear_sq_integrable (α : GeometricGeneratorCurvatureComparison.TermIndex) : IntegrableOn
    (fun t : ℝ=>(GeometricGeneratorCurvatureComparison.linearCoefficient G c i hBU v V hpV hr t α)^2)
    (Icc 0 T) volume := by
  let A : ℝ := GeometricGeneratorCurvatureComparison.derivativeCoefficient G c i hBU α*
    GeometricGeneratorCurvatureComparison.projectionNorm rank b r α.2.2
  let B : ℝ := 4*CoulombBallSobolev.criticalConstant*
    GeometricGeneratorCurvatureComparison.metricCoefficient G c i hBU α
  have hc := critical_component_integrable G c u v hT orbitU orbitV i hBU V hpV hr α.2.2.1 α.2.2.2
  have hmajor : IntegrableOn
      (fun t : ℝ=>2*A^2+2*B^2*‖ConstructedCurvatureGradientFields.critical V hpV hr α.2.2.1 α.2.2.2 t‖^2)
      (Icc 0 T) volume :=
    (integrableOn_const (measure_Icc_lt_top.ne)).add (hc.const_mul _)
  apply hmajor.mono'
    ((GeometricGeneratorCurvatureComparison.linearCoefficient_stronglyMeasurable G c i hBU v V hpV hr α).pow 2).aestronglyMeasurable
  filter_upwards [] with t
  change ‖(GeometricGeneratorCurvatureComparison.linearCoefficient G c i hBU v V hpV hr t α)^2‖≤_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (A+B*‖ConstructedCurvatureGradientFields.critical V hpV hr α.2.2.1 α.2.2.2 t‖)^2≤_
  nlinarith [sq_nonneg (A-B*‖ConstructedCurvatureGradientFields.critical V hpV hr α.2.2.1 α.2.2.2 t‖)]

theorem curvatureCoefficient_integrable : IntegrableOn
    (GeometricGeneratorCurvatureComparison.curvatureCoefficient G c i hBU v V hpV hr) (Icc 0 T) volume := by
  have hs := integrable_finsetSum Finset.univ (fun α _=>
    linear_sq_integrable G c u v hT orbitU orbitV i hBU V hpV hr α)
  change IntegrableOn (fun t : ℝ=>
    (2*(Fintype.card GeometricGeneratorCurvatureComparison.TermIndex : ℝ))*
      (∑ α : GeometricGeneratorCurvatureComparison.TermIndex,
        (GeometricGeneratorCurvatureComparison.linearCoefficient G c i hBU v V hpV hr t α)^2)/
      (GeometricGeneratorCurvatureComparison.coercivity G c i hBU)^2) (Icc 0 T) volume
  simp only [div_eq_mul_inv]
  exact (hs.const_mul _).mul_const _

theorem generatorCoefficient_integrable : IntegrableOn
    (GeometricGeneratorCurvatureComparison.generatorCoefficient G c i hBU v V hpV hr) (Icc 0 T) volume :=
  ((curvatureCoefficient_integrable G c u v hT orbitU orbitV i hBU V hpV hr).const_mul 8).add
    (GeometricGeneratorDifferenceEstimate.weight_integrable G c i hBU v V)

end
end YangMillsUniqueness.Geometry.GeometricGeneratorCoefficientIntegrable
