import YangMillsUniqueness.Geometry.GeometricPhysicalHodgeCutoffData
import YangMillsUniqueness.Geometry.ConstructedNormalizedRelativeHodge
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureDifferenceLocal
import YangMillsUniqueness.Analysis.ConstructedCurvatureNativeChartValue
import YangMillsUniqueness.Spatial.CompactNativeSobolevGraph
import YangMillsUniqueness.Geometry.GeometricMetricSecondForcingEstimate

/-! Recovery with an outer cutoff preserves the single physical energy
cutoff. The bounded inverse chart map controls the full H1 graph norm,
including its value and all weak derivative components. -/
namespace YangMillsUniqueness.Spatial.PhysicalH1Recovery
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} (w : Window2)
  (hInv : ContDiffOn ℝ (⊤ : ℕ∞) w.chart.symm w.chart.target)
  {b a : Domain} (η : ContDiffBump b) (φ : ContDiffBump a)
  (hη : tsupport η⊆w.toWindow.image)
  {ψ : Domain → ℝ} (hψ : ∀ y∈w.U,ψ y=φ (w.chart y))
  (hηφ : ∀ x,φ x*η x=φ x)
local notation "v" => TwoFormCutoffInverseRecovery.inverseWindow w hInv

include hψ hηφ in
theorem value_recovery (Z : TwoFormCutoffH1Operator.Fields rank) (F : Domain → TensorFiber rank)
    (hZ : ∀ z : TwoFormCutoffH1Operator.Pair,GlobalSobolevGraph.value (Z z) =ᵐ[w.sourceMeasure]
      fun y => ψ y • principal (jacobian w y) (F (NonlinearChartMeasure.point w.chart y)) z.1 z.2)
    (j k : Fin 4) :
    GlobalSobolevGraph.value (TwoFormCutoffH1Operator.operator v hInv η hη j k Z) =ᵐ[volume]
      fun x => φ x • F x j k := by
  have hCut : ∀ z : TwoFormCutoffH1Operator.Pair,GlobalSobolevGraph.value (Z z) =ᵐ[w.sourceMeasure]
      fun y => principal (jacobian w y)
        ((φ (NonlinearChartMeasure.point w.chart y)) • F (NonlinearChartMeasure.point w.chart y)) z.1 z.2 := by
    intro z
    filter_upwards [hZ z,ae_restrict_mem w.open_patch.measurableSet] with y hz hy
    rw [hz,hψ y hy,NonlinearChartMeasure.point_eq _ (w.patch_source hy)]
    change φ (w.chart y) • principalL (jacobian w y) (F (w.chart y)) z.1 z.2 =
      principalL (jacobian w y) (φ (w.chart y) • F (w.chart y)) z.1 z.2
    rw [map_smul]
    rfl
  have he := TwoFormCutoffInverseRecovery.value_recovery w hInv η hη Z
    (fun x => φ x • F x) hCut j k
  filter_upwards [he] with x hx
  rw [hx]
  simp only [PiLp.smul_apply,smul_smul,mul_comm (η x),hηφ x]

include hψ hηφ in
theorem graph_recovery (Z : TwoFormCutoffH1Operator.Fields rank) (F : Domain → TensorFiber rank)
    (hZ : ∀ z : TwoFormCutoffH1Operator.Pair,GlobalSobolevGraph.value (Z z) =ᵐ[w.sourceMeasure]
      fun y => ψ y • principal (jacobian w y) (F (NonlinearChartMeasure.point w.chart y)) z.1 z.2)
    (P : Fin 4 → Fin 4 → GlobalSobolevGraph.Space rank)
    (hP : ∀ j k,GlobalSobolevGraph.value (P j k) =ᵐ[volume] fun x => φ x • F x j k)
    (j k : Fin 4) : TwoFormCutoffH1Operator.operator v hInv η hη j k Z=P j k :=
  CompactNativeSobolevGraph.global_eq_of_value_eq _ _
    (Lp.ext ((value_recovery w hInv η φ hη hψ hηφ Z F hZ j k).trans (hP j k).symm))

omit φ hψ hηφ in
theorem norm_operator_sq_le (Z : TwoFormCutoffH1Operator.Fields rank) (j k : Fin 4) :
    ‖TwoFormCutoffH1Operator.operator v hInv η hη j k Z‖^2 ≤
      (∑ z : TwoFormCutoffH1Operator.Pair,
        (TwoFormCutoffH1Operator.scalarBound (rank := rank) v hInv η hη j k z)^2)*
      ∑ z : TwoFormCutoffH1Operator.Pair,‖Z z‖^2 := by
  have hn := TwoFormCutoffH1Operator.norm_operator_apply_le v hInv η hη j k Z
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  exact hs.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)

end
end YangMillsUniqueness.Spatial.PhysicalH1Recovery

namespace YangMillsUniqueness.Geometry.GeometricPhysicalH1Recovery
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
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
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)

variable
  (hpU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)
local notation "e" => ConstructedCommonHodgeWindow.inner U V d (1/64 : ℝ)
local notation "w" => NormalizedChartTransitionWindow.window e
local notation "d₁" => GeometricPhysicalHodgeCutoffData.datum G c i hBU u v U V d
local notation "φ" => GeometricPhysicalHodgeCutoffData.energyCutoff G c i hBU u v U V d
local notation "η" => GeometricPhysicalHodgeCutoffData.outerCutoff G c i hBU u v U V d
local notation "ψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff G c i hBU u v U V d
local notation "hψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d
local notation "hsψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_compact G c i hBU u v U V d
local notation "hψU" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_support G c i hBU u v U V d
local notation "hbψ" => (fun x _ => GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d x)
local notation "hLψ" => GeometricPhysicalHodgeCutoffData.derivativeBound_nonneg G c i hBU u v U V d
local notation "hdψ" => (fun x _ => GeometricPhysicalHodgeCutoffData.derivative_le G c i hBU u v U V d x)
local notation "hφU" => GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d₁
local notation "hφV" => GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d₁
local notation "hi" => NormalizedChartTransitionWindow.inverse_smooth (CompactBundleCover.centers i) q
local notation "bw" => TwoFormCutoffInverseRecovery.inverseWindow w hi
local notation "hη" => GeometricPhysicalHodgeCutoffData.outer_support_image G c i hBU u v U V d

def leftFields (t : ℝ) : TwoFormCutoffH1Operator.Fields rank := fun z =>
  GlobalSobolevGraph.ofWeakGradient
    (ConstructedNormalizedCompactHodge.curvature U e hψ hψU hbψ t z.1 z.2)
    (ConstructedNormalizedCompactHodge.gradient U hpU hr e hψ hψU hbψ hLψ hdψ t z.1 z.2)
    (ConstructedNormalizedCompactHodge.weakGradient U hpU hr e hψ hsψ hψU hbψ hLψ hdψ t z.1 z.2)

def rightFields (t : ℝ) : TwoFormCutoffH1Operator.Fields rank := fun z =>
  GlobalSobolevGraph.ofWeakGradient
    (ConstructedNormalizedCompactHodge.curvature V e hψ hψU hbψ t z.1 z.2)
    (ConstructedNormalizedCompactHodge.gradient V hpV hr e hψ hψU hbψ hLψ hdψ t z.1 z.2)
    (ConstructedNormalizedCompactHodge.weakGradient V hpV hr e hψ hsψ hψU hbψ hLψ hdψ t z.1 z.2)

def fields (t : ℝ) : TwoFormCutoffH1Operator.Fields rank :=
  leftFields G c i hBU u v U V d hpU hr t-rightFields G c i hBU u v U V d hpV hr t

theorem left_value_ae {t : ℝ} (ht : t∈Ioc 0 T) (z : TwoFormCutoffH1Operator.Pair) :
    GlobalSobolevGraph.value (leftFields G c i hBU u v U V d hpU hr t z) =ᵐ[(w).sourceMeasure]
      fun y => ψ y • C2ChartCoefficients.principal (C2ChartCoefficients.jacobian w y)
        ((U.node (projIcc 0 T hT.le t)).connection.curvature (NonlinearChartMeasure.point (w).chart y)) z.1 z.2 := by
  have hc := ae_mono (Measure.restrict_le_self (s := (w).U))
    (CompactTwoFormHodge.value_ae (w).open_patch.measurableSet hψ hψU hbψ
      (ConstructedNormalizedCurvatureFlux.curvature U e t) z.1 z.2)
  have hn := ConstructedCurvatureNativeChartValue.value_ae U w
    (NormalizedChartTransitionWindow.window_smooth e) (NormalizedChartTransitionWindow.window_image e) ht z.1 z.2
  filter_upwards [hc,hn] with y hc hn
  change CompactTwoFormHodge.value (w).open_patch.measurableSet hψ hψU hbψ
    (ConstructedNormalizedCurvatureFlux.curvature U e t) z.1 z.2 y=_
  exact hc.trans (congrArg (fun a : MatrixFiber rank => ψ y • a) hn)

theorem right_value_ae {t : ℝ} (ht : t∈Ioc 0 T) (z : TwoFormCutoffH1Operator.Pair) :
    GlobalSobolevGraph.value (rightFields G c i hBU u v U V d hpV hr t z) =ᵐ[(w).sourceMeasure]
      fun y => ψ y • C2ChartCoefficients.principal (C2ChartCoefficients.jacobian w y)
        ((V.node (projIcc 0 T hT.le t)).connection.curvature (NonlinearChartMeasure.point (w).chart y)) z.1 z.2 := by
  have hc := ae_mono (Measure.restrict_le_self (s := (w).U))
    (CompactTwoFormHodge.value_ae (w).open_patch.measurableSet hψ hψU hbψ
      (ConstructedNormalizedCurvatureFlux.curvature V e t) z.1 z.2)
  have hn := ConstructedCurvatureNativeChartValue.value_ae V w
    (NormalizedChartTransitionWindow.window_smooth e) (NormalizedChartTransitionWindow.window_image e) ht z.1 z.2
  filter_upwards [hc,hn] with y hc hn
  change CompactTwoFormHodge.value (w).open_patch.measurableSet hψ hψU hbψ
    (ConstructedNormalizedCurvatureFlux.curvature V e t) z.1 z.2 y=_
  exact hc.trans (congrArg (fun a : MatrixFiber rank => ψ y • a) hn)

theorem left_recovery {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    TwoFormCutoffH1Operator.operator bw hi η hη j k (leftFields G c i hBU u v U V d hpU hr t)=
      GeometricPhysicalCurvatureH1Local.path G c i hBU u U d₁ φ hφU hpU hr j k t := by
  apply PhysicalH1Recovery.graph_recovery w hi η φ hη
    (fun y hy => GeometricPhysicalHodgeCutoffData.normalizedCutoff_eq G c i hBU u v U V d hy)
    (GeometricPhysicalHodgeCutoffData.weighted_outer_one G c i hBU u v U V d)
    (leftFields G c i hBU u v U V d hpU hr t)
    (fun x => (U.node (projIcc 0 T hT.le t)).connection.curvature x)
    (left_value_ae G c i hBU u v U V d hpU hr ht)
    (fun j k => GeometricPhysicalCurvatureH1Local.path G c i hBU u U d₁ φ hφU hpU hr j k t)
  intro a b
  rw [GeometricPhysicalCurvatureH1Local.value_path G c i hBU u U d₁ φ hφU hpU hr ht]
  exact ConstructedLocalizedCurvatureDualPrimitive.curvature_ae U (BumpScalarProductData.data φ)
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d₁ φ hφU) a b t

theorem right_recovery {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    TwoFormCutoffH1Operator.operator bw hi η hη j k (rightFields G c i hBU u v U V d hpV hr t)=
      GeometricPhysicalCurvatureH1Local.path G c i hBU v V d₁ φ hφV hpV hr j k t := by
  apply PhysicalH1Recovery.graph_recovery w hi η φ hη
    (fun y hy => GeometricPhysicalHodgeCutoffData.normalizedCutoff_eq G c i hBU u v U V d hy)
    (GeometricPhysicalHodgeCutoffData.weighted_outer_one G c i hBU u v U V d)
    (rightFields G c i hBU u v U V d hpV hr t)
    (fun x => (V.node (projIcc 0 T hT.le t)).connection.curvature x)
    (right_value_ae G c i hBU u v U V d hpV hr ht)
    (fun j k => GeometricPhysicalCurvatureH1Local.path G c i hBU v V d₁ φ hφV hpV hr j k t)
  intro a b
  rw [GeometricPhysicalCurvatureH1Local.value_path G c i hBU v V d₁ φ hφV hpV hr ht]
  exact ConstructedLocalizedCurvatureDualPrimitive.curvature_ae V (BumpScalarProductData.data φ)
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU v V d₁ φ hφV) a b t

theorem difference_recovery {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    TwoFormCutoffH1Operator.operator bw hi η hη j k (fields G c i hBU u v U V d hpU hpV hr t)=
      GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d₁ φ hφU hφV hpU hpV hr j k t := by
  unfold fields GeometricPhysicalCurvatureDifferenceLocal.path
  rw [map_sub]
  exact congrArg₂ (fun x y : GlobalSobolevGraph.Space rank => x-y)
    (left_recovery G c i hBU u v U V d hpU hr ht j k)
    (right_recovery G c i hBU u v U V d hpV hr ht j k)

theorem field_norm_sq (t : ℝ) (z : TwoFormCutoffH1Operator.Pair) :
    ‖fields G c i hBU u v U V d hpU hpV hr t z‖^2=
      ‖ConstructedNormalizedRelativeHodge.value U V e hψ hψU hbψ t z.1 z.2‖^2+
      ‖ConstructedNormalizedRelativeHodge.gradient U V hpU hpV hr e hψ hψU hbψ hLψ hdψ t z.1 z.2‖^2 := by
  rw [GlobalSobolevGraph.norm_sq]
  change ‖GlobalSobolevGraph.value (_-_)‖^2+‖GlobalSobolevGraph.gradient (_-_)‖^2=_
  rw [map_sub,map_sub]
  rfl

theorem physical_component_h1_le {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    ‖GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d₁ φ hφU hφV hpU hpV hr j k t‖^2≤
      (∑ z : TwoFormCutoffH1Operator.Pair,(TwoFormCutoffH1Operator.scalarBound (rank := rank) bw hi η hη j k z)^2)*
      (∑ z : TwoFormCutoffH1Operator.Pair,
        (‖ConstructedNormalizedRelativeHodge.value U V e hψ hψU hbψ t z.1 z.2‖^2+
        ‖ConstructedNormalizedRelativeHodge.gradient U V hpU hpV hr e hψ hψU hbψ hLψ hdψ t z.1 z.2‖^2)) := by
  rw [←difference_recovery G c i hBU u v U V d hpU hpV hr ht]
  have hn := PhysicalH1Recovery.norm_operator_sq_le w hi η hη
    (fields G c i hBU u v U V d hpU hpV hr t) j k
  simpa only [field_norm_sq G c i hBU u v U V d hpU hpV hr t] using hn


def inverseConstant : ℝ := ∑ α : TwoFormCutoffH1Operator.Pair,
  ∑ z : TwoFormCutoffH1Operator.Pair,(TwoFormCutoffH1Operator.scalarBound (rank := rank) bw hi η hη α.1 α.2 z)^2

theorem inverseConstant_nonneg : 0 ≤ inverseConstant G c i hBU u v U V d :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem physical_h1_le {t : ℝ} (ht : t∈Ioc 0 T) :
    GeometricMetricSecondForcingEstimate.h1Energy G c i hBU u v U V d₁ hpU hpV hr t≤
      inverseConstant G c i hBU u v U V d*
        ((∑ z : TwoFormCutoffH1Operator.Pair,‖ConstructedNormalizedRelativeHodge.value U V e hψ hψU hbψ t z.1 z.2‖^2)+
        ∑ z : TwoFormCutoffH1Operator.Pair,
          ‖ConstructedNormalizedRelativeHodge.gradient U V hpU hpV hr e hψ hψU hbψ hLψ hdψ t z.1 z.2‖^2) := by
  change (∑ α : TwoFormCutoffH1Operator.Pair,
    ‖GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d₁ φ hφU hφV hpU hpV hr α.1 α.2 t‖^2)≤_
  calc
    _ ≤ ∑ α : TwoFormCutoffH1Operator.Pair,
      (∑ z : TwoFormCutoffH1Operator.Pair,(TwoFormCutoffH1Operator.scalarBound (rank := rank) bw hi η hη α.1 α.2 z)^2)*
      (∑ z : TwoFormCutoffH1Operator.Pair,
        (‖ConstructedNormalizedRelativeHodge.value U V e hψ hψU hbψ t z.1 z.2‖^2+
        ‖ConstructedNormalizedRelativeHodge.gradient U V hpU hpV hr e hψ hψU hbψ hLψ hdψ t z.1 z.2‖^2)) :=
      Finset.sum_le_sum (fun α _ => physical_component_h1_le G c i hBU u v U V d hpU hpV hr ht α.1 α.2)
    _ = _ := by
      rw [←Finset.sum_mul,Finset.sum_add_distrib]
      rfl

theorem value_energy_le (t : ℝ) :
    (∑ z : TwoFormCutoffH1Operator.Pair,‖ConstructedNormalizedRelativeHodge.value U V e hψ hψU hbψ t z.1 z.2‖^2)≤
      ConstructedNormalizedRelativeHodge.valueEnergy U V e t := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  have hn := CompactTwoFormDifference.norm_value_difference_le (w).open_patch.measurableSet hψ hψU hbψ
    (ConstructedNormalizedCurvatureFlux.curvature U e t) (ConstructedNormalizedCurvatureFlux.curvature V e t) j k
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

theorem physical_h1_le_native {t : ℝ} (ht : t∈Ioc 0 T) :
    GeometricMetricSecondForcingEstimate.h1Energy G c i hBU u v U V d₁ hpU hpV hr t≤
      inverseConstant G c i hBU u v U V d*
        (ConstructedNormalizedRelativeHodge.valueEnergy U V e t+
        ∑ z : TwoFormCutoffH1Operator.Pair,
          ‖ConstructedNormalizedRelativeHodge.gradient U V hpU hpV hr e hψ hψU hbψ hLψ hdψ t z.1 z.2‖^2) :=
  (physical_h1_le G c i hBU u v U V d hpU hpV hr ht).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (value_energy_le G c i hBU u v U V d t) _)
      (inverseConstant_nonneg G c i hBU u v U V d))

end
end YangMillsUniqueness.Geometry.GeometricPhysicalH1Recovery
