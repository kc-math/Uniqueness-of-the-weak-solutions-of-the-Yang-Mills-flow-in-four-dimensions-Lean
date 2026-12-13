import YangMillsUniqueness.Geometry.GeometricNormalizedCompactLowerTime
import YangMillsUniqueness.Geometry.GeometricNormalizedCompactFluxTime
import YangMillsUniqueness.Geometry.NormalizedSmallHodgeWindow

/-! The actual right-hand side of the SAME chosen-window curvature
Hodge estimate is integrable in time. Its integral is an explicit finite
sum of squared norms of the existing genuine curvature, compact flux
divergence and differentiated-metric time classes. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedHodgeTimeEnergy
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3800000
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
local notation "D₀" => NormalizedSmallHodgeWindow.window O d (1/64 : ℝ)
local notation "e" => NormalizedInteriorTransitionWindow.inner D₀
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "Lχ" => NormalizedHodgeCutoff.derivativeBound e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

def valueClass (a k : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (NormalizedChartTransitionWindow.window e).sourceMeasure) 2 ν :=
  GeometricNormalizedCurvatureTime.valueClass G c i hBU u O e a k

def divergenceClass (l : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (volume : Measure Domain)) 2 ν :=
  GeometricNormalizedCompactFluxTime.workingClass G c i hBU u O D₀ s l

def lowerClass (l : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (volume : Measure Domain)) 2 ν :=
  GeometricNormalizedCompactLowerTime.lowerClass G c i hBU u O e (χ).contDiff hbχ s l

def bound : ℝ := 24*Lχ^2*(∑ a : Fin 4,∑ k : Fin 4,‖valueClass G c i hBU u O d a k‖^2)+
  48*(∑ l : Fin 4,‖divergenceClass G c i hBU u O d l‖^2)+48*(∑ l : Fin 4,‖lowerClass G c i hBU u O d l‖^2)

theorem valueEnergy_integrable : Integrable (NormalizedSmallHodgeWindow.valueEnergy O d) ν :=
  integrable_finsetSum Finset.univ (fun a _ => integrable_finsetSum Finset.univ (fun k _ =>
    (GeometricNormalizedCurvatureTime.value_memLp G c i hBU u O e a k).norm.integrable_sq))

theorem valueEnergy_integral : (∫ t,NormalizedSmallHodgeWindow.valueEnergy O d t ∂ν)=
    ∑ a : Fin 4,∑ k : Fin 4,‖valueClass G c i hBU u O d a k‖^2 := by
  change (∫ t,∑ a : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O e t a k‖^2 ∂ν)=_
  rw [integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum Finset.univ (fun k _ =>
    (GeometricNormalizedCurvatureTime.value_memLp G c i hBU u O e a k).norm.integrable_sq))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum Finset.univ (fun k _ => (GeometricNormalizedCurvatureTime.value_memLp G c i hBU u O e a k).norm.integrable_sq)]
  exact Finset.sum_congr rfl (fun k _ => BochnerL2Energy.integral_eq_norm_sq _ _ (GeometricNormalizedCurvatureTime.valueClass_ae G c i hBU u O e a k))

theorem lowerEnergy_integrable : Integrable (NormalizedSmallHodgeWindow.lowerEnergy O d) ν :=
  GeometricNormalizedCompactLowerTime.lowerEnergy_integrable G c i hBU u O e (χ).contDiff
    (NormalizedHodgeCutoff.support_window e s) hbχ s

theorem lowerEnergy_integral : (∫ t,NormalizedSmallHodgeWindow.lowerEnergy O d t ∂ν)=
    ∑ l : Fin 4,‖lowerClass G c i hBU u O d l‖^2 :=
  GeometricNormalizedCompactLowerTime.lowerEnergy_integral G c i hBU u O e (χ).contDiff
    (NormalizedHodgeCutoff.support_window e s) hbχ s

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)

theorem divergenceEnergy_integrable : Integrable (NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr) ν :=
  integrable_finsetSum Finset.univ (fun l _ =>
    (GeometricNormalizedCompactFluxTime.working_memLp G c i hBU u O D₀ hpositive hr s l).norm.integrable_sq)

theorem divergenceEnergy_integral : (∫ t,NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t ∂ν)=
    ∑ l : Fin 4,‖divergenceClass G c i hBU u O d l‖^2 := by
  change (∫ t,∑ l : Fin 4,‖GeometricNormalizedCompactFluxTime.workingDivergence G c i hBU u O D₀ hpositive hr s t l‖^2 ∂ν)=_
  rw [integral_finsetSum Finset.univ (fun l _ =>
    (GeometricNormalizedCompactFluxTime.working_memLp G c i hBU u O D₀ hpositive hr s l).norm.integrable_sq)]
  exact Finset.sum_congr rfl (fun l _ => BochnerL2Energy.integral_eq_norm_sq _ _
    (GeometricNormalizedCompactFluxTime.workingClass_ae G c i hBU u O D₀ hpositive hr s l))

def rhs (t : ℝ) : ℝ := 24*Lχ^2*NormalizedSmallHodgeWindow.valueEnergy O d t+
  48*NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t+48*NormalizedSmallHodgeWindow.lowerEnergy O d t

theorem rhs_integrable : Integrable (rhs G c i hBU u O d hpositive hr) ν :=
  (((valueEnergy_integrable G c i hBU u O d).const_mul (24*Lχ^2)).add
    ((divergenceEnergy_integrable G c i hBU u O d hpositive hr).const_mul 48)).add
      ((lowerEnergy_integrable G c i hBU u O d).const_mul 48)

theorem rhs_integral : (∫ t,rhs G c i hBU u O d hpositive hr t ∂ν)=bound G c i hBU u O d := by
  have hv := (valueEnergy_integrable G c i hBU u O d).const_mul (24*Lχ^2)
  have hd := (divergenceEnergy_integrable G c i hBU u O d hpositive hr).const_mul 48
  have hl := (lowerEnergy_integrable G c i hBU u O d).const_mul 48
  calc
    _ = (∫ t,24*Lχ^2*NormalizedSmallHodgeWindow.valueEnergy O d t ∂ν)+
        (∫ t,48*NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t ∂ν)+
        (∫ t,48*NormalizedSmallHodgeWindow.lowerEnergy O d t ∂ν) :=
      (integral_add (hv.add hd) hl).trans
        (congrArg (fun z : ℝ => z+(∫ t,48*NormalizedSmallHodgeWindow.lowerEnergy O d t ∂ν)) (integral_add hv hd))
    _ = 24*Lχ^2*(∫ t,NormalizedSmallHodgeWindow.valueEnergy O d t ∂ν)+
        48*(∫ t,NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t ∂ν)+
        48*(∫ t,NormalizedSmallHodgeWindow.lowerEnergy O d t ∂ν) := by
      rw [integral_const_mul,integral_const_mul,integral_const_mul]
    _ = _ := by rw [valueEnergy_integral G c i hBU u O d,divergenceEnergy_integral G c i hBU u O d hpositive hr,
      lowerEnergy_integral G c i hBU u O d]; rfl

end
end YangMillsUniqueness.Geometry.GeometricNormalizedHodgeTimeEnergy
