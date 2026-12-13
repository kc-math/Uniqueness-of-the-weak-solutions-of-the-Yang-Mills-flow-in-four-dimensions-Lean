import YangMillsUniqueness.Geometry.GeometricNormalizedCurvatureTime
import YangMillsUniqueness.Geometry.ConstructedNormalizedCompactHodge
import YangMillsUniqueness.Geometry.NormalizedCutoffGradientOperator
import YangMillsUniqueness.Analysis.BochnerL2Energy

/-! Actual L2 time classes of the SAME compact curvature values and
differentiated-metric lower terms. Bounded scalar operators on the
actual global cutoff values construct the metric lower time class;
its energy integrability and norm bound are derived, not assumed. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedCompactLowerTime
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3600000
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
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)
variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)

def valueClass (a k : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (volume : Measure Domain)) 2 ν :=
  (NormalizedCompactFluxOperators.valueOperator d hχ hχbound).compLpL 2 ν
    (GeometricNormalizedCurvatureTime.valueClass G c i hBU u O d a k)

theorem valueClass_ae (a k : Fin 4) : valueClass G c i hBU u O d hχ hχbound a k =ᵐ[ν]
    fun t => ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t a k := by
  filter_upwards [(NormalizedCompactFluxOperators.valueOperator d hχ hχbound).coeFn_compLpL
      (GeometricNormalizedCurvatureTime.valueClass G c i hBU u O d a k),
    GeometricNormalizedCurvatureTime.valueClass_ae G c i hBU u O d a k] with t he hv
  change valueClass G c i hBU u O d hχ hχbound a k t=_ at he
  rw [he,hv]
  exact (NormalizedCutoffGradientOperator.value_eq d hχ hχU hχbound (ConstructedNormalizedCurvatureFlux.curvature O d t) a k).symm

theorem norm_valueClass_le (a k : Fin 4) : ‖valueClass G c i hBU u O d hχ hχbound a k‖≤
    ‖GeometricNormalizedCurvatureTime.valueClass G c i hBU u O d a k‖ := by
  have hn : ‖NormalizedCompactFluxOperators.valueOperator (rank := rank) d hχ hχbound‖≤1 :=
    SupportedScalarExtension.norm_operator_le (w).open_patch.measurableSet hχ.continuous (by norm_num : (0 : ℝ)≤1) hχbound 2
  exact ((NormalizedCompactFluxOperators.valueOperator d hχ hχbound).norm_compLp_le _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg (GeometricNormalizedCurvatureTime.valueClass G c i hBU u O d a k)))

variable {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)

def lowerOperator (j l : Fin 4) (z : GlobalSmoothTwoFormFlux.Pair) :
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ] Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  BoundedScalarLpOperator.operator ((NormalizedSmoothTwoFormFlux.productData s z.1 z.2 j l).derivative j) 2

def lower (t : ℝ) (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  GlobalSmoothTwoFormFlux.lower (NormalizedSmoothTwoFormFlux.productData s)
    (ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t) l

def lowerClass (l : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (volume : Measure Domain)) 2 ν :=
  ∑ j : Fin 4,∑ z : GlobalSmoothTwoFormFlux.Pair,
    (lowerOperator s j l z).compLpL 2 ν
      (valueClass G c i hBU u O d hχ hχbound z.1 z.2)

theorem lowerClass_ae (l : Fin 4) : lowerClass G c i hBU u O d hχ hχbound s l =ᵐ[ν]
    fun t => lower G c i hBU u O d hχ hχU hχbound s t l := by
  filter_upwards [HilbertArrayLp.lp_sum_ae ν 2 Finset.univ (fun j : Fin 4 => ∑ z : GlobalSmoothTwoFormFlux.Pair,
      (lowerOperator s j l z).compLpL 2 ν
        (valueClass G c i hBU u O d hχ hχbound z.1 z.2)),
    ae_all_iff.mpr (fun j : Fin 4 => HilbertArrayLp.lp_sum_ae ν 2 Finset.univ (fun z : GlobalSmoothTwoFormFlux.Pair =>
      (lowerOperator s j l z).compLpL 2 ν
        (valueClass G c i hBU u O d hχ hχbound z.1 z.2))),
    ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun z : GlobalSmoothTwoFormFlux.Pair =>
      (lowerOperator s j l z).coeFn_compLpL
        (valueClass G c i hBU u O d hχ hχbound z.1 z.2))),
    ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 => valueClass_ae G c i hBU u O d hχ hχU hχbound a k))] with t hs hj hm hv
  change lowerClass G c i hBU u O d hχ hχbound s l t=_ at hs
  rw [hs]
  change (∑ j : Fin 4,(∑ z : GlobalSmoothTwoFormFlux.Pair,
    (lowerOperator s j l z).compLpL 2 ν
      (valueClass G c i hBU u O d hχ hχbound z.1 z.2)) t)=_
  apply Finset.sum_congr rfl
  intro j _
  rw [hj j]
  apply Finset.sum_congr rfl
  intro z _
  rw [hm j z,hv z.1 z.2]
  rfl

theorem lower_memLp (l : Fin 4) : MemLp (fun t => lower G c i hBU u O d hχ hχU hχbound s t l) 2 ν :=
  MemLp.ae_eq (lowerClass_ae G c i hBU u O d hχ hχU hχbound s l) (Lp.memLp (lowerClass G c i hBU u O d hχ hχbound s l))

theorem lowerEnergy_integrable : Integrable (fun t => NormalizedSmoothMetricHodge.lowerEnergy s
    (ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t)) ν :=
  integrable_finsetSum Finset.univ (fun l _ => (lower_memLp G c i hBU u O d hχ hχU hχbound s l).norm.integrable_sq)

theorem lowerEnergy_integral : (∫ t,NormalizedSmoothMetricHodge.lowerEnergy s
    (ConstructedNormalizedCompactHodge.curvature O d hχ hχU hχbound t) ∂ν)=
      ∑ l : Fin 4,‖lowerClass G c i hBU u O d hχ hχbound s l‖^2 := by
  change (∫ t,∑ l : Fin 4,‖lower G c i hBU u O d hχ hχU hχbound s t l‖^2 ∂ν)=_
  rw [integral_finsetSum Finset.univ (fun l _ => (lower_memLp G c i hBU u O d hχ hχU hχbound s l).norm.integrable_sq)]
  exact Finset.sum_congr rfl (fun l _ => BochnerL2Energy.integral_eq_norm_sq _ _ (lowerClass_ae G c i hBU u O d hχ hχU hχbound s l))

end
end YangMillsUniqueness.Geometry.GeometricNormalizedCompactLowerTime
