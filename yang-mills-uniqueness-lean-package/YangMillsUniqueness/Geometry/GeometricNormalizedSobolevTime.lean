import YangMillsUniqueness.Geometry.GeometricNormalizedGradientTime
import YangMillsUniqueness.Analysis.GlobalSobolevTime

/-! The SAME cutoff curvature is a genuine L2-in-time path in the
actual complete global H1 graph. Its value and gradient projections
are exactly the previously constructed time classes. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedSobolevTime
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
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
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
local notation "e" => NormalizedInteriorTransitionWindow.inner (NormalizedSmallHodgeWindow.window O d (1/64 : ℝ))
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "hUχ" => NormalizedHodgeCutoff.support_window e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "hLχ" => NormalizedHodgeCutoff.derivativeBound_nonneg e s
local notation "hdχ" => (fun x _ => NormalizedHodgeCutoff.derivative_le e s x)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

def value (t : ℝ) (a k : Fin 4) : GlobalSobolevGraph.Value rank :=
  ConstructedNormalizedCompactHodge.curvature O e (χ).contDiff hUχ hbχ t a k

def valueClass (a k : Fin 4) : Lp (GlobalSobolevGraph.Value rank) 2 ν :=
  GeometricNormalizedCompactLowerTime.valueClass G c i hBU u O e (χ).contDiff hbχ a k

theorem valueClass_ae (a k : Fin 4) : valueClass G c i hBU u O d a k =ᵐ[ν]
    fun t => value G c i hBU u O d t a k :=
  GeometricNormalizedCompactLowerTime.valueClass_ae G c i hBU u O e (χ).contDiff hUχ hbχ a k

theorem value_memLp (a k : Fin 4) : MemLp (fun t => value G c i hBU u O d t a k) 2 ν :=
  MemLp.ae_eq (valueClass_ae G c i hBU u O d a k) (Lp.memLp (valueClass G c i hBU u O d a k))

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hr : 0<r)

theorem weakGradient (t : ℝ) (a k : Fin 4) : WeakGradient univ (value G c i hBU u O d t a k)
    (NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k) :=
  ConstructedNormalizedCompactHodge.weakGradient O hpositive hr e (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ t a k

def path (a k : Fin 4) (t : ℝ) : GlobalSobolevGraph.Space rank :=
  GlobalCriticalPathMeasurability.graph (fun t => value G c i hBU u O d t a k)
    (fun t => NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k)
    (fun t => weakGradient G c i hBU u O d hpositive hr t a k) t

theorem path_memLp (a k : Fin 4) : MemLp (path G c i hBU u O d hpositive hr a k) 2 ν :=
  GlobalSobolevTime.graph_memLp (fun t => value G c i hBU u O d t a k)
    (fun t => NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k)
    (fun t => weakGradient G c i hBU u O d hpositive hr t a k)
    (ConstructedNormalizedCompactMeasurability.value_stronglyMeasurable O e (χ).contDiff hUχ hbχ a k)
    (GeometricNormalizedGradientTime.gradient_stronglyMeasurable G c i hBU u O d hpositive hr a k)
    (value_memLp G c i hBU u O d a k)
    (GeometricNormalizedGradientTime.gradient_memLp G c i hBU u O d hpositive hr a k)

def spaceTimeClass (a k : Fin 4) : Lp (GlobalSobolevGraph.Space rank) 2 ν :=
  (path_memLp G c i hBU u O d hpositive hr a k).toLp (path G c i hBU u O d hpositive hr a k)

theorem spaceTimeClass_ae (a k : Fin 4) : spaceTimeClass G c i hBU u O d hpositive hr a k =ᵐ[ν]
    path G c i hBU u O d hpositive hr a k := MemLp.coeFn_toLp _

theorem value_projection (a k : Fin 4) : (GlobalSobolevGraph.value (rank := rank)).compLpL 2 ν
    (spaceTimeClass G c i hBU u O d hpositive hr a k)=valueClass G c i hBU u O d a k := by
  apply Lp.ext
  filter_upwards [(GlobalSobolevGraph.value (rank := rank)).coeFn_compLpL (spaceTimeClass G c i hBU u O d hpositive hr a k),
    spaceTimeClass_ae G c i hBU u O d hpositive hr a k,valueClass_ae G c i hBU u O d a k] with t hp hg hv
  rw [hp,hg,hv]
  rfl

theorem gradient_projection (a k : Fin 4) : (GlobalSobolevGraph.gradient (rank := rank)).compLpL 2 ν
    (spaceTimeClass G c i hBU u O d hpositive hr a k)=
      GeometricNormalizedGradientTime.gradientClass G c i hBU u O d hpositive hr a k := by
  apply Lp.ext
  filter_upwards [(GlobalSobolevGraph.gradient (rank := rank)).coeFn_compLpL (spaceTimeClass G c i hBU u O d hpositive hr a k),
    spaceTimeClass_ae G c i hBU u O d hpositive hr a k,
    GeometricNormalizedGradientTime.gradientClass_ae G c i hBU u O d hpositive hr a k] with t hp hg hv
  rw [hp,hg,hv]
  rfl

theorem norm_spaceTimeClass_sq (a k : Fin 4) : ‖spaceTimeClass G c i hBU u O d hpositive hr a k‖^2=
    ‖valueClass G c i hBU u O d a k‖^2+
      ‖GeometricNormalizedGradientTime.gradientClass G c i hBU u O d hpositive hr a k‖^2 :=
  GlobalSobolevTime.norm_graphClass_sq (fun t => value G c i hBU u O d t a k)
    (fun t => NormalizedSmallHodgeWindow.gradient O d hpositive hr t a k)
    (fun t => weakGradient G c i hBU u O d hpositive hr t a k)
    (ConstructedNormalizedCompactMeasurability.value_stronglyMeasurable O e (χ).contDiff hUχ hbχ a k)
    (GeometricNormalizedGradientTime.gradient_stronglyMeasurable G c i hBU u O d hpositive hr a k)
    (value_memLp G c i hBU u O d a k)
    (GeometricNormalizedGradientTime.gradient_memLp G c i hBU u O d hpositive hr a k) _ _
    (valueClass_ae G c i hBU u O d a k)
    (GeometricNormalizedGradientTime.gradientClass_ae G c i hBU u O d hpositive hr a k)

theorem sum_spaceTimeClass_norm_sq_le :
    (∑ a : Fin 4,∑ k : Fin 4,‖spaceTimeClass G c i hBU u O d hpositive hr a k‖^2)≤
      (∑ a : Fin 4,∑ k : Fin 4,‖valueClass G c i hBU u O d a k‖^2)+
        GeometricNormalizedHodgeTimeEnergy.bound G c i hBU u O d := by
  simp_rw [norm_spaceTimeClass_sq G c i hBU u O d hpositive hr,Finset.sum_add_distrib]
  exact add_le_add_right (GeometricNormalizedGradientTime.sum_gradient_norm_sq_le G c i hBU u O d hpositive hr) _

end
end YangMillsUniqueness.Geometry.GeometricNormalizedSobolevTime
