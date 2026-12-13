import YangMillsUniqueness.Geometry.GeometricRelativeCovariantCurvatureOverlap
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureChartTime

/-! The actual two-flow derivative overlap coefficient is a nonnegative
strongly measurable scalar on all times, with EXACT positive-time
identification and an actual native higher-energy bound. No time L1
or time-weighted PDE estimate is asserted. -/
namespace YangMillsUniqueness.Geometry.GeometricRelativeOverlapCoefficientTime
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
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  (y : Domain) {bL bR : Domain} {rL rR : ℝ}
  (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
local notation "e" => BundleOverlapBallRefinement.window o y bL bR rL rR d
local notation "wL" => BundleOverlapWeakH1.leftWindow2 e
local notation "hL" => BundleOverlapBallRefinement.left_image o y bL bR rL rR d
local notation "hSmooth" => GeometricCovariantCurvatureOverlap.leftSmooth G c o y d
variable
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  {T : ℝ} {z : Initial G c} (u : Fin 2 → Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : ∀ k,GeometricBallTemporalCoulomb.Output G c i hBL (u k) hT PL)
  (V : ∀ k,GeometricBallTemporalCoulomb.Output G c j hBR (u k) hT PR)
  (hpositiveL : ∀ k,∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL (u k) t))
  (hpositiveR : ∀ k,∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
      (GeometricPhysicalBallPath.connectionPath G c j hBR (u k) t))
  (hrL : 0<rL) (hrR : 0<rR)

def coefficient (t : ℝ) : ℝ :=
  ConstructedHigherCurvatureChartTime.energy (U 1) (hpositiveL 1) hrL wL hSmooth hL t
local notation "Λ" => coefficient G c o y d hBL u U hpositiveL hrL

theorem coefficient_nonneg (t : ℝ) : 0≤Λ t := by
  unfold coefficient ConstructedHigherCurvatureChartTime.energy
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
theorem coefficient_stronglyMeasurable : StronglyMeasurable Λ :=
  ConstructedHigherCurvatureChartTime.energy_stronglyMeasurable (U 1) (hpositiveL 1) hrL wL hSmooth hL

theorem coefficient_zero {t : ℝ} (ht : t∉Ioc 0 T) : Λ t=0 := by
  simp only [coefficient,ConstructedHigherCurvatureChartTime.energy,
    ConstructedHigherCurvatureChartTime.critical_zero (U 1) (hpositiveL 1) hrL wL hSmooth hL ht,
    norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero]

theorem coefficient_at (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Λ t=GeometricRelativeCovariantCurvatureOverlap.secondDerivativeCriticalEnergy
      G c o y d hBL u U hpositiveL hrL t ht := by
  have he (a b k : Fin 4) :
      ConstructedHigherCurvatureChartTime.critical (U 1) (hpositiveL 1) hrL wL hSmooth hL a b k t=
      GeometricRelativeCovariantCurvatureOverlap.secondDerivativeCritical G c o y d hBL u U hpositiveL hrL t ht a b k :=
    ConstructedHigherCurvatureChartTime.critical_at (U 1) (hpositiveL 1) hrL wL hSmooth hL
      (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) a b k
  unfold coefficient ConstructedHigherCurvatureChartTime.energy
    GeometricRelativeCovariantCurvatureOverlap.secondDerivativeCriticalEnergy
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun k _ => congrArg (fun C => ‖C‖^2) (he a b k))))

def nativeCurvatureCriticalEnergy (t : ℝ) : ℝ :=
  ConstructedHigherCurvatureChartTime.nativeCriticalEnergy (U 1) (hpositiveL 1) hrL t
def nativeFirstEnergy (t : ℝ) : ℝ :=
  ConstructedHigherCurvatureMeasurability.firstEnergy (U 1) (hpositiveL 1) hrL t
def nativeSecondEnergy (t : ℝ) : ℝ :=
  ConstructedHigherCurvatureMeasurability.secondEnergy (U 1) (hpositiveL 1) hrL t
def chartConstant : ℝ := ConstructedHigherCurvatureChartTime.chartConstant (rank := rank) wL
local notation "EF" => nativeCurvatureCriticalEnergy G c hBL u U hpositiveL hrL
local notation "Y" => nativeFirstEnergy G c hBL u U hpositiveL hrL
local notation "Z" => nativeSecondEnergy G c hBL u U hpositiveL hrL
local notation "Cchart" => chartConstant G c o y d

theorem coefficient_le_native_second (t : ℝ) : Λ t≤Cchart*
    (EF t+8*(SmoothBallSobolev.smoothConstant : ℝ)^2*(Z t+(4/rL^2)*Y t)) := by
  have he := ConstructedHigherCurvatureChartTime.energy_le_second (U 1) (hpositiveL 1) hrL
    wL hSmooth hL (le_refl (UniformSmoothCoulombBall.rho rank)) t
  have hr : (2/rL)^2=4/rL^2 := by rw [div_pow]; norm_num
  exact he.trans_eq (congrArg (fun q : ℝ => Cchart*
    (EF t+8*(SmoothBallSobolev.smoothConstant : ℝ)^2*(Z t+q*Y t))) hr)

theorem nativeCurvatureCriticalEnergy_stronglyMeasurable : StronglyMeasurable EF :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (a : Fin 4×Fin 4) _ =>
    (ConstructedCurvatureGradientFields.critical_stronglyMeasurable (U 1) (hpositiveL 1) hrL a.1 a.2).norm.pow 2)
theorem nativeFirstEnergy_stronglyMeasurable : StronglyMeasurable Y :=
  ConstructedHigherCurvatureMeasurability.firstEnergy_stronglyMeasurable (U 1) (hpositiveL 1) hrL
theorem nativeSecondEnergy_stronglyMeasurable : StronglyMeasurable Z :=
  ConstructedHigherCurvatureMeasurability.secondEnergy_stronglyMeasurable (U 1) (hpositiveL 1) hrL

def weightedCoefficient (t : ℝ) : ℝ := t*Λ t
theorem weightedCoefficient_stronglyMeasurable :
    StronglyMeasurable (weightedCoefficient G c o y d hBL u U hpositiveL hrL) :=
  stronglyMeasurable_id.mul (coefficient_stronglyMeasurable G c o y d hBL u U hpositiveL hrL)
theorem weightedCoefficient_nonneg (t : ℝ) :
    0≤weightedCoefficient G c o y d hBL u U hpositiveL hrL t := by
  by_cases ht : 0≤t
  · exact mul_nonneg ht (coefficient_nonneg G c o y d hBL u U hpositiveL hrL t)
  · have hn : t∉Ioc 0 T := fun h => ht h.1.le
    change 0≤t*Λ t
    rw [coefficient_zero G c o y d hBL u U hpositiveL hrL hn,mul_zero]

local notation "EL" => GeometricRelativeCovariantCurvatureOverlap.leftRelativeEnergy G c o y d hBL u U hpositiveL hrL
local notation "ER" => GeometricRelativeCovariantCurvatureOverlap.rightRelativeEnergy G c o y d hBR u V hpositiveR hrR
local notation "FL" => GeometricRelativeCovariantCurvatureOverlap.secondLeftCriticalEnergy G c o y d hBL u U hpositiveL hrL
local notation "FR" => GeometricRelativeCovariantCurvatureOverlap.secondRightCriticalEnergy G c o y d hBR u V hpositiveR hrR
local notation "AL" => GeometricRelativeCovariantCurvatureOverlap.leftConnection G c o y d hBL u U
local notation "AR" => GeometricRelativeCovariantCurvatureOverlap.rightConnection G c o y d hBR u V
local notation "H" => GeometricRelativeCovariantCurvatureOverlap.endpoint G c o y d hBL hBR u U V

theorem total_relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ER t≤4*EL t+16*‖H t‖^2*Λ t+
      16*‖AL 0 t-AL 1 t‖^2*FL t+16*‖AR 0 t-AR 1 t‖^2*FR t := by
  have he := GeometricRelativeCovariantCurvatureOverlap.total_relative_energy_le G c o y d hBL hBR
    u U V hpositiveL hpositiveR hrL hrR t ht
  exact he.trans_eq (congrArg (fun q : ℝ => 4*EL t+16*‖H t‖^2*q+
    16*‖AL 0 t-AL 1 t‖^2*FL t+16*‖AR 0 t-AR 1 t‖^2*FR t)
    (coefficient_at G c o y d hBL u U hpositiveL hrL t ht).symm)

end
end YangMillsUniqueness.Geometry.GeometricRelativeOverlapCoefficientTime
