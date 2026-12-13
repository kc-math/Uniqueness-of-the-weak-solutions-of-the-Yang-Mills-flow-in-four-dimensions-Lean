import YangMillsUniqueness.Geometry.ConstructedNormalizedCovariantFlux
import YangMillsUniqueness.Geometry.NormalizedMetricFluxForcingIdentification
import YangMillsUniqueness.Geometry.GeometricNormalizedForcing

/-! The SAME geometric normalized forcing equals the actual covariant
metric curvature-flux divergence at almost every positive time. The
common spatial test equation proves the equality. Its genuine time-L2
class and bound follow from the existing physical velocity class. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedFluxForcing
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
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
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
local notation "d₀" => NormalizedInteriorTransitionWindow.inner d
local notation "w" => NormalizedChartTransitionWindow.window d₀
local notation "hw" => NormalizedChartTransitionWindow.window_image d₀

theorem two_integral {t : ℝ} (ht : t∈Ioc 0 T) (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (l : Fin 4) (v : MatrixFiber rank) :
    (∫ y,GeometricNormalizedMetricEquation.twoTerm G c i d φ hφ hc (HilbertArrayLp.single l v)
      (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.curvature
      (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.two y ∂(w).sourceMeasure)=
    NormalizedMetricFluxScalarTesting.pair d₀ (ConstructedNormalizedCurvatureFlux.curvature O d₀ t)
      (CompactSingleLieOneForm.derivative φ l v hφ hc (w).sourceMeasure)
      (ConstructedNormalizedCovariantFlux.connection O d₀ t)
      (CompactSingleLieOneForm.value φ l v hφ hc (w).sourceMeasure (⊤ : ℝ≥0∞)) := by
  unfold GeometricNormalizedMetricEquation.twoTerm
  rw [LocalChartSingleTest.derivative_eq,LocalChartSingleTest.value_eq]
  have ha := ConstructedNormalizedCovariantFlux.connection_eq O d₀ t
  change ConstructedNormalizedCovariantFlux.connection O d₀ t=
    C2ChartOneForm.valueL w hw 2 (by norm_num) (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.two at ha
  rw [←ha]
  apply integral_congr_ae
  filter_upwards [ConstructedNormalizedCovariantFlux.curvature_tensor_at O d₀ ht] with y hF
  change NormalizedMetricPointwisePairing.two (NormalizedChartMetric.metric q y)
      (fun a k => C2ChartOneForm.principalPull w hw
        (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.curvature y a k) _=
    NormalizedMetricPointwisePairing.two (NormalizedChartMetric.metric q y)
      (fun a k => ConstructedNormalizedCurvatureFlux.curvature O d₀ t a k y) _
  congr 1
  exact funext (fun a => funext (fun k => hF a k))

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)

theorem ae_weighted_forcing_eq_divergence : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    GeometricNormalizedForcing.value G c i hBU u O d t=
      ConstructedNormalizedCovariantFlux.divergence O hpositive hr d₀ t := by
  filter_upwards [GeometricNormalizedForcing.ae_scalar_equation G c i hBU u O d,
    ae_restrict_mem measurableSet_Ioo] with t ht hI
  have hp : t∈Ioc 0 T := ⟨hI.1,hI.2.le⟩
  apply NormalizedMetricFluxForcingIdentification.weighted_forcing_eq_divergence d₀ G
    (ConstructedNormalizedCovariantFlux.connection O d₀ t) (GeometricNormalizedForcing.value G c i hBU u O d t)
    (ConstructedNormalizedCurvatureFlux.curvature O d₀ t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d₀ t)
    (ConstructedNormalizedCovariantFlux.covariant O hpositive hr d₀ t)
  · exact NormalizedChartTransitionWindow.curvature_weakGradient d₀ O hpositive hr t
  · exact ConstructedNormalizedCovariantFlux.covariant_ae O hpositive hr d₀ t
  · exact ConstructedNormalizedCovariantFlux.connection_mem O d₀ t
  · exact GeometricNormalizedForcing.value_mem_lie G c i hBU u O d t
  · exact ConstructedCurvatureChartCovariant.value_skew O w (NormalizedChartTransitionWindow.window_smooth d₀) hw t
  · exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun k =>
      ConstructedCurvatureChartCovariant.value_mem O hr w (NormalizedChartTransitionWindow.window_smooth d₀) hw t a k))
  · exact ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun k =>
      ConstructedCurvatureChartCovariant.covariant_mem O hpositive hr w (NormalizedChartTransitionWindow.window_smooth d₀) hw t a k))
  · intro φ hφ hc hu l v hv
    have hLie : ∀ j,(HilbertArrayLp.single l v) j∈G.lie := by
      intro j
      simp only [HilbertArrayLp.single_apply,PiLp.toLp_apply,Pi.single_apply]
      split_ifs
      · exact hv
      · exact G.lie.zero_mem
    have heq := ht φ hφ hc hu (HilbertArrayLp.single l v) hLie
    rw [two_integral G c i hBU u O d hp φ hφ hc l v] at heq
    simpa only [LocalChartSingleTest.inner_single] using heq

theorem divergence_memLp : MemLp (ConstructedNormalizedCovariantFlux.divergence O hpositive hr d₀) 2
    (volume.restrict (Ioo (0 : ℝ) T)) :=
  MemLp.ae_eq (ae_weighted_forcing_eq_divergence G c i hBU u O d hpositive hr)
    (GeometricNormalizedForcing.value_memLp G c i hBU u O d)

def divergenceClass : Lp (Lp (CoefficientFiber rank) 2 (w).sourceMeasure) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (divergence_memLp G c i hBU u O d hpositive hr).toLp
    (ConstructedNormalizedCovariantFlux.divergence O hpositive hr d₀)

theorem divergenceClass_ae : divergenceClass G c i hBU u O d hpositive hr =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
    ConstructedNormalizedCovariantFlux.divergence O hpositive hr d₀ := MemLp.coeFn_toLp _

theorem divergenceClass_eq : divergenceClass G c i hBU u O d hpositive hr=
    GeometricNormalizedForcing.timeClass G c i hBU u O d := by
  apply Lp.ext
  filter_upwards [divergenceClass_ae G c i hBU u O d hpositive hr,
    GeometricNormalizedForcing.timeClass_ae G c i hBU u O d,
    ae_weighted_forcing_eq_divergence G c i hBU u O d hpositive hr] with t hd hq he
  rw [hd,hq]
  exact he.symm

theorem norm_divergenceClass_le : ‖divergenceClass G c i hBU u O d hpositive hr‖≤
    ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖*
      ‖GeometricTemporalMetricForcing.physicalVelocityClass G c i hBU u‖ := by
  rw [divergenceClass_eq]
  exact GeometricNormalizedForcing.norm_timeClass_le G c i hBU u O d

theorem ae_norm_divergence_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ‖ConstructedNormalizedCovariantFlux.divergence O hpositive hr d₀ t‖≤
      ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖*
        ‖GeometricPhysicalBallPath.velocity G c i hBU u t‖ := by
  filter_upwards [ae_weighted_forcing_eq_divergence G c i hBU u O d hpositive hr] with t he
  rw [←he]
  exact GeometricNormalizedForcing.norm_value_le G c i hBU u O d t

end
end YangMillsUniqueness.Geometry.GeometricNormalizedFluxForcing
