import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureMetricEnergy
import YangMillsUniqueness.Spatial.CutoffCurvatureComponentNorm

/-! The SAME physical cutoff curvature has an exact component/tensor
norm identity and a positive intrinsic metric energy comparison. Actual
L2 time continuity also gives continuity of that metric energy. -/
namespace YangMillsUniqueness.Geometry.GeometricMetricCurvatureComponentNorm
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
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
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)

abbrev Pair := Fin 4×Fin 4
local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d
local notation "hχU" => GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d
local notation "hχB" => GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d χ hχU
local notation "C" => GeometricPhysicalCurvatureDifferenceLocal.curvature G c i hBU u v U V χ
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU

def sumComponent (t : ℝ) : ℝ := ∑ α : Pair,‖C α.1 α.2 t‖^2

def coercivity : ℝ := (1/2 : ℝ)*((s).densityLower/(s).traceBound^2)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem coercivity_pos : 0<coercivity G c i hBU := MetricTensorCutoffEnergy.lower_coefficient_pos s

theorem sum_component_eq_norm (t : ℝ) : sumComponent G c i hBU u v U V d t=
    ‖GeometricPhysicalCurvatureMetricEnergy.native G c i hBU u v U V d t‖^2 := by
  calc
    _ = ∑ α : Pair,‖CutoffCurvatureComponentNorm.component b r χ
        (GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t) α.1 α.2‖^2 :=
      Finset.sum_congr rfl (fun α _ => congrArg (fun z : GlobalSobolevGraph.Value rank => ‖z‖^2)
        (GeometricPhysicalCurvatureDifferenceLocal.curvature_eq_cutoff_difference G c i hBU u v U V χ α.1 α.2 t))
    _ = _ := CutoffCurvatureComponentNorm.sum_component_sq b r χ hχB _

theorem sum_component_le_energy (t : ℝ) : sumComponent G c i hBU u v U V d t≤
    GeometricPhysicalCurvatureMetricEnergy.energy G c i hBU u v U V d t/coercivity G c i hBU := by
  have hb := (GeometricPhysicalCurvatureMetricEnergy.energy_bounds G c i hBU u v U V d t).1
  change coercivity G c i hBU*‖GeometricPhysicalCurvatureMetricEnergy.native G c i hBU u v U V d t‖^2≤_ at hb
  rw [←sum_component_eq_norm G c i hBU u v U V d t] at hb
  exact (le_div_iff₀ (coercivity_pos G c i hBU)).mpr (by simpa only [mul_comm] using hb)

theorem continuous_energy : Continuous (GeometricPhysicalCurvatureMetricEnergy.energy G c i hBU u v U V d) := by
  have hc (α β : Pair) : Continuous (GeometricPhysicalCurvatureMetricEnergy.componentEnergy G c i hBU u v U V d α β) :=
    (GeometricPhysicalCurvatureDifferenceLocal.continuous_curvature G c i hBU u v U V χ α.1 α.2).inner
      ((GeometricPhysicalCurvatureMetricEnergy.multiplier G c i hBU u v U V d α β).continuous.comp
        (GeometricPhysicalCurvatureDifferenceLocal.continuous_curvature G c i hBU u v U V χ β.1 β.2))
  have hs : Continuous (fun t => (1/2 : ℝ)*∑ α : Pair,∑ β : Pair,
      GeometricPhysicalCurvatureMetricEnergy.componentEnergy G c i hBU u v U V d α β t) :=
    continuous_const.mul (continuous_finsetSum Finset.univ
      (fun α _ => continuous_finsetSum Finset.univ (fun β _ => hc α β)))
  exact hs.congr (fun t => (GeometricPhysicalCurvatureMetricEnergy.energy_eq_sum G c i hBU u v U V d t).symm)

end
end YangMillsUniqueness.Geometry.GeometricMetricCurvatureComponentNorm
