import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceEstimate
import YangMillsUniqueness.Geometry.GeometricCurvatureTestTimeEvolution
import YangMillsUniqueness.Geometry.GeometricTemporalMetricEvolution

/-! The generator comparison is instantiated by the same two actual
geometric outputs and their transformed physical velocities. The
curvature error has a constructed nonnegative integrable coefficient.
The forcing difference is retained: estimating it by actual covariant
curvature derivatives, and closing curvature energy, remain separate. -/

namespace YangMillsUniqueness.Geometry.GeometricGeneratorDifferenceEstimate
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)

def forcingDifference (t : ℝ) :=
  GeometricTemporalBallFields.forcing G c i hBU u U t-GeometricTemporalBallFields.forcing G c i hBU v V t

def energy (t : ℝ) : ℝ :=
  ‖U.temporal.velocity t-V.temporal.velocity t‖^2+‖U.temporal.spatial t-V.temporal.spatial t‖^2

def weight (t : ℝ) : ℝ := 128*CoulombBallSobolev.criticalConstant^2*‖V.temporal.critical t‖^2

theorem weight_nonneg (t : ℝ) : 0≤weight G c i hBU v V t := by
  dsimp only [weight]
  positivity

theorem weight_integrable : IntegrableOn (weight G c i hBU v V) (Icc (0 : ℝ) T) :=
  ((Lp.memLp V.temporal.critical).integrable_norm_pow (by decide : 2≠0)).const_mul _

theorem forcing_eq : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ConstructedGeneratorDifferenceFields.forcing U V t=forcingDifference G c i hBU u v U V t := by
  filter_upwards [GeometricTemporalMetricEvolution.forcing_ae G c i hBU u U,
    GeometricTemporalMetricEvolution.forcing_ae G c i hBU v V] with t hu hv
  exact congrArg₂ (fun a b => a-b) hu hv

theorem ae_energy_bound (hr : 0<r) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    energy G c i hBU u v U V t≤8*‖forcingDifference G c i hBU u v U V t‖^2+
      weight G c i hBU v V t*‖GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t‖^2 := by
  have he := ConstructedGeneratorDifferenceEstimate.curvature_energy_bound U V hr
    (UniformSmoothCoulombBall.absorption rank)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
  filter_upwards [he,forcing_eq G c i hBU u v U V] with t he hf
  rw [hf] at he
  change energy G c i hBU u v U V t≤8*‖forcingDifference G c i hBU u v U V t‖^2+
    128*CoulombBallSobolev.criticalConstant^2*
      ‖GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t‖^2*‖V.temporal.critical t‖^2 at he
  dsimp only [weight]
  nlinarith only [he]

theorem energy_integrable : IntegrableOn (energy G c i hBU u v U V) (Icc (0 : ℝ) T) :=
  ((((Lp.memLp U.temporal.velocity).mono_measure Measure.restrict_le_self).sub
      ((Lp.memLp V.temporal.velocity).mono_measure Measure.restrict_le_self)).integrable_norm_pow (by decide : 2≠0)).add
    (((Lp.memLp U.temporal.spatial).sub (Lp.memLp V.temporal.spatial)).integrable_norm_pow (by decide : 2≠0))

theorem forcing_sq_integrable : IntegrableOn
    (fun t => ‖forcingDifference G c i hBU u v U V t‖^2) (Icc (0 : ℝ) T) :=
  ((GeometricTemporalMetricEvolution.forcing_memLp G c i hBU u U).sub
    (GeometricTemporalMetricEvolution.forcing_memLp G c i hBU v V)).integrable_norm_pow (by decide : 2≠0)

theorem weighted_curvature_integrable : IntegrableOn
    (fun t => weight G c i hBU v V t*‖GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t‖^2)
    (Icc (0 : ℝ) T) := by
  have hc : ContinuousOn
      (fun t => ‖GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t‖^2) (Icc (0 : ℝ) T) :=
    ((GeometricCurvatureTestTimeEvolution.continuous_difference G c i hBU u v U V).norm.pow 2).continuousOn
  exact BilinearPrimitiveChain.integrable_right (ContinuousLinearMap.mul ℝ ℝ)
    (weight_integrable G c i hBU v V) hc

theorem integrated_energy_bound (hr : 0<r) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ τ in Icc 0 t,energy G c i hBU u v U V τ)≤
      8*(∫ τ in Icc 0 t,‖forcingDifference G c i hBU u v U V τ‖^2)+
      ∫ τ in Icc 0 t,weight G c i hBU v V τ*‖GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V τ‖^2 := by
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hEi := (energy_integrable G c i hBU u v U V).mono_set hsub
  have hFi := (forcing_sq_integrable G c i hBU u v U V).mono_set hsub
  have hWi := (weighted_curvature_integrable G c i hBU u v U V).mono_set hsub
  have he := integral_mono_ae hEi ((hFi.const_mul 8).add hWi)
    (ae_restrict_of_ae_restrict_of_subset hsub (ae_energy_bound G c i hBU u v U V hr))
  simpa only [Pi.add_apply,integral_add (hFi.const_mul 8) hWi,integral_const_mul] using he

end
end YangMillsUniqueness.Geometry.GeometricGeneratorDifferenceEstimate
