import YangMillsUniqueness.Geometry.MetricCurvatureFlux
import YangMillsUniqueness.Geometry.GeometricTemporalMetricCriticalTests
import YangMillsUniqueness.Geometry.GeometricPositiveCurvatureRegularity
import YangMillsUniqueness.Analysis.ConstructedCurvatureLieFields

/-! The metric flux and its actual covariant divergence for the SAME
constructed geometric temporal Coulomb curvature. Retained positive-time
proper smooth representatives derive the weak product rule. The field
is strongly measurable and proper-Lie valued, with every differentiated
metric coefficient explicit. Identification with metric-weighted flow
forcing and time L2 derivative estimates remain separate obligations. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalMetricFlux
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open GeometricTemporalBallFields MetricCurvatureFluxCoefficients
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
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
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "p" => CompactBundleCover.centers i

def flux (j l : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 2 μ :=
  MetricCurvatureFlux.flux s (fun a b => ConstructedCurvatureGradientFields.value O a b t) j l

def fluxGradient (j l : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  MetricCurvatureFlux.fluxGradient s (fun a b => ConstructedCurvatureGradientFields.value O a b t)
    (fun a b => ConstructedCurvatureGradientFields.covariant O hpositive hr a b t) j l

def divergence (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  MetricCurvatureFlux.divergence s (fun a b => ConstructedCurvatureGradientFields.value O a b t)
    (fun a b => ConstructedCurvatureGradientFields.covariant O hpositive hr a b t)

theorem flux_at {t : ℝ} (ht : t∈Ioc 0 T) (j l : Fin 4) : flux G c i hBU u O j l t =ᵐ[μ] fun x =>
    ∑ z : MetricCurvatureFlux.Pair,coefficient p z.1 z.2 j l x •
      GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x z.1 z.2 := by
  have hv (a b : Fin 4) : ConstructedCurvatureGradientFields.value O a b t =ᵐ[μ] fun x =>
      GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x a b := by
    rw [ConstructedCurvatureGradientFields.value_at O ht]
    exact ConstructedPositiveCurvatureRegularity.component_ae O a b t
  filter_upwards [MetricCurvatureFlux.flux_ae s (fun a b => ConstructedCurvatureGradientFields.value O a b t) j l,
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (hv a))] with x he hv
  change flux G c i hBU u O j l t x=_ at he
  rw [he]
  exact Finset.sum_congr rfl (fun z _ => by rw [hv z.1 z.2])

theorem flux_covariant_at {t : ℝ} (ht : t∈Ioc 0 T) (j l : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (ball b r) (nodeAt G c i hBU u O t).connection.two
      (flux G c i hBU u O j l t) (fluxGradient G c i hBU u O hpositive hr j l t) := by
  apply MetricCurvatureFlux.flux_has_covariantGradient s (nodeAt G c i hBU u O t).connection.two
    (fun a b => ConstructedCurvatureGradientFields.value O a b t)
    (fun a b => ConstructedCurvatureGradientFields.gradient O hpositive hr a b t)
    (fun a b => ConstructedCurvatureGradientFields.covariant O hpositive hr a b t)
    (fun a b => ConstructedCurvatureGradientFields.gradient_weak O hpositive hr a b t)
  intro a b
  have he := ConstructedCurvatureGradientFields.covariant_ae O hpositive hr ht a b
  rwa [ConstructedCurvatureGradientFields.value_at O ht]

theorem divergence_stronglyMeasurable : StronglyMeasurable (divergence G c i hBU u O hpositive hr) :=
  MetricCurvatureFlux.divergence_stronglyMeasurable s
    (fun t a b => ConstructedCurvatureGradientFields.value O a b t)
    (fun t a b => ConstructedCurvatureGradientFields.covariant O hpositive hr a b t)
    (ConstructedCurvatureGradientFields.value_stronglyMeasurable O)
    (ConstructedCurvatureGradientFields.covariant_stronglyMeasurable O hpositive hr)

theorem divergence_mem_lie (t : ℝ) : ∀ᵐ x ∂μ,∀ l,divergence G c i hBU u O hpositive hr t x l∈G.lie :=
  MetricCurvatureFlux.divergence_mem s G.lie
    (fun a b => ConstructedCurvatureGradientFields.value O a b t)
    (fun a b => ConstructedCurvatureGradientFields.covariant O hpositive hr a b t)
    (fun a b => ConstructedCurvatureLieFields.value_mem O hr a b t)
    (fun a b => ConstructedCurvatureLieFields.covariant_mem O hpositive hr a b t)

theorem divergence_at {t : ℝ} (ht : t∈Ioc 0 T) : ∀ᵐ x ∂μ,∀ l,
    divergence G c i hBU u O hpositive hr t x l=∑ j : Fin 4,∑ z : MetricCurvatureFlux.Pair,
      (derivative p z.1 z.2 j l j x • GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x z.1 z.2+
        coefficient p z.1 z.2 j l x • ConstructedCurvatureGradientFields.covariant O hpositive hr z.1 z.2 t x j) := by
  let F := fun a b => ConstructedCurvatureGradientFields.value O a b t
  let C := fun a b => ConstructedCurvatureGradientFields.covariant O hpositive hr a b t
  have hv (a b : Fin 4) : F a b =ᵐ[μ] fun x => GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t x a b := by
    dsimp only [F]
    rw [ConstructedCurvatureGradientFields.value_at O ht]
    exact ConstructedPositiveCurvatureRegularity.component_ae O a b t
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (MetricCurvatureFlux.divergenceComponent s F C),
    ae_all_iff.mpr (MetricCurvatureFlux.divergenceComponent_ae s F C),
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (hv a))] with x ha he hv
  change divergence G c i hBU u O hpositive hr t x=_ at ha
  rw [ha]
  intro l
  change MetricCurvatureFlux.divergenceComponent s F C l x=_
  rw [he l]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun z _ => by rw [hv z.1 z.2]))

theorem norm_divergence_le (t : ℝ) : ‖divergence G c i hBU u O hpositive hr t‖≤
    ∑ l : Fin 4,∑ j : Fin 4,∑ z : MetricCurvatureFlux.Pair,
      (derivativeBound (V := MatrixFiber rank) s z.1 z.2 j l j*‖ConstructedCurvatureGradientFields.value O z.1 z.2 t‖+
        bound (V := MatrixFiber rank) s z.1 z.2 j l*
          ‖CompactScalarGradient.project (GeometricBallSmoothEquation.patch G c i hBU).window j
            (ConstructedCurvatureGradientFields.covariant O hpositive hr z.1 z.2 t)‖) :=
  MetricCurvatureFlux.norm_divergence_le s _ _

end
end YangMillsUniqueness.Geometry.GeometricTemporalMetricFlux
