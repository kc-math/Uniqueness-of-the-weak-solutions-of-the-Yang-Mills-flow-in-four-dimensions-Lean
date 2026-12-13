import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureH1Local
import YangMillsUniqueness.Geometry.GeometricPhysicalH1Recovery
import YangMillsUniqueness.Spatial.SmoothTwoFormLowerBound

/-! The SAME physical cutoff H1 graph is quantitatively controlled by
the actual normalized curvature values and actual metric-flux divergence.
The full inverse-chart graph norm and differentiated-metric term remain. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalHodgeGraphBound
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
abbrev Pair := Fin 4 × Fin 4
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
  {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
local notation "P" => GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr
local notation "Z" => GeometricNormalizedNativeComponents.fields G c i hBU u O d hpositive hr
local notation "fw" => GeometricNormalizedNativeComponents.window G c i hBU u O d
local notation "hi" => GeometricNormalizedNativeComponents.inverse_smooth G c i hBU u O d
local notation "bw" => TwoFormCutoffInverseRecovery.inverseWindow fw hi
local notation "e" => NormalizedInteriorTransitionWindow.inner (NormalizedSmallHodgeWindow.window O d (1/64 : ℝ))
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "Lχ" => NormalizedHodgeCutoff.derivativeBound e s
local notation "hUχ" => NormalizedHodgeCutoff.support_window e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "CF" => ConstructedNormalizedCurvatureFlux.curvature O e
local notation "V" => GeometricNormalizedSobolevTime.value G c i hBU u O d
local notation "DG" => NormalizedSmallHodgeWindow.gradient O d hpositive hr

def inverseConstant : ℝ := ∑ z : Pair,∑ v : Pair,
  (TwoFormCutoffH1Operator.scalarBound (rank := rank) bw hi φ hφ z.1 z.2 v)^2

theorem inverseConstant_nonneg : 0≤ inverseConstant G c i hBU u O d φ hφ :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem graph_energy_le_inverse (t : ℝ) :
    (∑ z : Pair,‖P z.1 z.2 t‖^2)≤ inverseConstant G c i hBU u O d φ hφ*
      ∑ z : Pair,‖Z t z‖^2 := by
  calc
    _ ≤ ∑ z : Pair,(∑ v : Pair,
        (TwoFormCutoffH1Operator.scalarBound (rank := rank) bw hi φ hφ z.1 z.2 v)^2)*
          ∑ v : Pair,‖Z t v‖^2 := by
      apply Finset.sum_le_sum
      intro z _
      exact PhysicalH1Recovery.norm_operator_sq_le fw hi φ hφ (Z t) z.1 z.2
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem normalized_value_norm_le (j k : Fin 4) (t : ℝ) : ‖V t j k‖≤‖CF t j k‖ :=
  CompactCovariantTwoForm.value_norm_le (NormalizedChartTransitionWindow.window e).open_patch.measurableSet
    (χ).contDiff hUχ hbχ (CF t) j k

theorem normalized_value_energy_le (t : ℝ) :
    (∑ z : Pair,‖V t z.1 z.2‖^2)≤NormalizedSmallHodgeWindow.valueEnergy O d t := by
  change _≤∑ j : Fin 4,∑ k : Fin 4,‖CF t j k‖^2
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _)
    (normalized_value_norm_le G c i hBU u O d j k t) 2))

theorem normalized_lower_energy_le (t : ℝ) :
    NormalizedSmallHodgeWindow.lowerEnergy O d t≤
      SmoothTwoFormLowerBound.constant (NormalizedSmoothTwoFormFlux.productData s)*
        NormalizedSmallHodgeWindow.valueEnergy O d t := by
  exact (SmoothTwoFormLowerBound.energy_le (NormalizedSmoothTwoFormFlux.productData s) (V t)).trans
    (mul_le_mul_of_nonneg_left (normalized_value_energy_le G c i hBU u O d t)
      (SmoothTwoFormLowerBound.constant_nonneg _))

theorem normalized_graph_energy_eq (t : ℝ) :
    (∑ z : Pair,‖Z t z‖^2)=(∑ z : Pair,‖V t z.1 z.2‖^2)+
      ∑ z : Pair,‖DG t z.1 z.2‖^2 := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  exact GlobalSobolevGraph.norm_sq _

def valueCoefficient : ℝ := 1+24*Lχ^2+
  48*SmoothTwoFormLowerBound.constant (NormalizedSmoothTwoFormFlux.productData s)

theorem valueCoefficient_nonneg : 0≤valueCoefficient G c i hBU u O d := by
  have h := SmoothTwoFormLowerBound.constant_nonneg (NormalizedSmoothTwoFormFlux.productData s)
  unfold valueCoefficient
  positivity

theorem normalized_graph_energy_le {t : ℝ} (ht : t∈Ioc 0 T) :
    (∑ z : Pair,‖Z t z‖^2)≤valueCoefficient G c i hBU u O d*NormalizedSmallHodgeWindow.valueEnergy O d t+
      48*NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t := by
  have hG := NormalizedSmallHodgeWindow.gradient_energy_at O d hpositive hr ht
  have hV := normalized_value_energy_le G c i hBU u O d t
  have hL := normalized_lower_energy_le G c i hBU u O d t
  rw [normalized_graph_energy_eq G c i hBU u O d hpositive hr]
  simp only [Fintype.sum_prod_type] at hV ⊢
  unfold valueCoefficient
  linarith

theorem graph_energy_le_hodge {t : ℝ} (ht : t∈Ioc 0 T) :
    (∑ z : Pair,‖P z.1 z.2 t‖^2)≤ inverseConstant G c i hBU u O d φ hφ*
      (valueCoefficient G c i hBU u O d*NormalizedSmallHodgeWindow.valueEnergy O d t+
        48*NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t) :=
  (graph_energy_le_inverse G c i hBU u O d φ hφ hpositive hr t).trans
    (mul_le_mul_of_nonneg_left (normalized_graph_energy_le G c i hBU u O d hpositive hr ht)
      (inverseConstant_nonneg G c i hBU u O d φ hφ))

end
end YangMillsUniqueness.Geometry.GeometricPhysicalHodgeGraphBound
