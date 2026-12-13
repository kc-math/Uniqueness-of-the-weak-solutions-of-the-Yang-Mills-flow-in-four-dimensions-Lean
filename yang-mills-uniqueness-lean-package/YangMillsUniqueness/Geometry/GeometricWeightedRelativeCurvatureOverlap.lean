import YangMillsUniqueness.Geometry.GeometricOpenRelativeCurvatureOverlap
import YangMillsUniqueness.Geometry.WeightedRelativeLpComparison

/-! SAME-scalar relative derivative comparison on the literal whole
principal overlap. The actual four outputs, endpoint, and critical second
curvature/derivative classes discharge every generic comparison identity. -/
namespace YangMillsUniqueness.Geometry.GeometricWeightedRelativeCurvatureOverlap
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
  {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hwL : o.leftWindow.image⊆ball bL rL) (hwR : o.rightWindow.image⊆ball bR rR)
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
local notation "μ" => domainMeasure o.U
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local notation "sL" => GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o
local notation "sR" => GeometricOpenCovariantCurvatureOverlap.rightSmooth G c o
local instance finite_overlap : IsFiniteMeasure μ := o.leftWindow.source_finite

variable {aχ : Domain} (χ : ContDiffBump aχ)
local notation "Mχ" => WeightedRelativeLpComparison.multiply wL χ
local notation "rawL" => GeometricOpenRelativeCurvatureOverlap.leftRelative G c o hBL hwL u U hpositiveL hrL
local notation "rawR" => GeometricOpenRelativeCurvatureOverlap.rightRelative G c o hBR hwR u V hpositiveR hrR
local notation "CL" => GeometricOpenRelativeCurvatureOverlap.leftCovariant G c o hBL hwL u U hpositiveL hrL
local notation "CR" => GeometricOpenRelativeCurvatureOverlap.rightCovariant G c o hBR hwR u V hpositiveR hrR
local notation "AL" => GeometricOpenRelativeCurvatureOverlap.leftConnection G c o hBL hwL u U
local notation "AR" => GeometricOpenRelativeCurvatureOverlap.rightConnection G c o hBR hwR u V
local notation "FL" => GeometricOpenRelativeCurvatureOverlap.leftCritical G c o hBL hwL u U hpositiveL hrL
local notation "FR" => GeometricOpenRelativeCurvatureOverlap.rightCritical G c o hBR hwR u V hpositiveR hrR
local notation "Q" => GeometricOpenRelativeCurvatureOverlap.overlapClass G c o hBL hBR hwL hwR u U V
local notation "H" => GeometricOpenRelativeCurvatureOverlap.endpoint G c o hBL hBR hwL hwR u U V
local notation "hQ" => GeometricOpenRelativeCurvatureOverlap.overlapClass_orthogonal G c o hBL hBR hwL hwR u U V
local notation "Dfour" => GeometricOpenRelativeCurvatureOverlap.secondDerivativeCritical G c o hBL hwL u U hpositiveL hrL

def leftRelative (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  Mχ (rawL t a b)

def rightRelative (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  Mχ (rawR t a b)
local notation "RL" => leftRelative G c o hBL hwL u U hpositiveL hrL χ
local notation "RR" => rightRelative G c o hBR hwR u V hpositiveR hrR χ

theorem leftRelative_ae (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    RL t a b=ᵐ[μ] fun x=>χ ((wL).chart x) • rawL t a b x :=
  WeightedRelativeLpComparison.multiply_ae wL χ (rawL t a b)

theorem rightRelative_ae (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    RR t a b=ᵐ[μ] fun x=>χ ((wL).chart x) • rawR t a b x :=
  WeightedRelativeLpComparison.multiply_ae wL χ (rawR t a b)

theorem relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ‖RR t a b‖^2≤4*‖RL t a b‖^2+
      16*‖H t‖^2*(∑ k : Fin 4,‖Dfour t ht a b k‖^2)+
      16*‖AL 0 t-AL 1 t‖^2*‖FL t a b‖^2+
      16*‖AR 0 t-AR 1 t‖^2*‖FR t a b‖^2 := by
  have he := WeightedRelativeLpComparison.norm_relative_sq_le wL χ (Q 0 t) (Q 1 t)
    (hQ 0 t) (hQ 1 t)
    (CL 0 t a b) (CL 1 t a b) (CR 0 t a b) (CR 1 t a b) (rawL t a b) (rawR t a b)
    (AL 0 t-AL 1 t) (AR 0 t-AR 1 t) (FL t a b) (FR t a b) (-H t) (Dfour t ht a b)
    (GeometricOpenRelativeCurvatureOverlap.endpoint_negative_ae G c o hBL hBR hwL hwR u U V t)
    (GeometricOpenRelativeCurvatureOverlap.secondDerivativeCritical_ae G c o hBL hwL u U hpositiveL hrL t ht a b)
    (GeometricOpenRelativeCurvatureOverlap.covariant_conjugate G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR 0 t ht a b)
    (GeometricOpenRelativeCurvatureOverlap.covariant_conjugate G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR 1 t ht a b)
    (GeometricOpenRelativeCurvatureOverlap.left_difference_eq G c o hBL hwL u U hpositiveL hrL t a b)
    (GeometricOpenRelativeCurvatureOverlap.right_difference_eq G c o hBR hwR u V hpositiveR hrR t a b)
  simpa only [leftRelative,rightRelative,norm_neg] using he

def leftRelativeEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖RL t a b‖^2

def rightRelativeEnergy (t : Icc (0 : ℝ) T) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,‖RR t a b‖^2

theorem total_relative_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    rightRelativeEnergy G c o hBR hwR u V hpositiveR hrR χ t≤
      4*leftRelativeEnergy G c o hBL hwL u U hpositiveL hrL χ t+
      16*‖H t‖^2*GeometricOpenRelativeCurvatureOverlap.secondDerivativeCriticalEnergy G c o hBL hwL u U hpositiveL hrL t ht+
      16*‖AL 0 t-AL 1 t‖^2*GeometricOpenRelativeCurvatureOverlap.secondLeftCriticalEnergy G c o hBL hwL u U hpositiveL hrL t+
      16*‖AR 0 t-AR 1 t‖^2*GeometricOpenRelativeCurvatureOverlap.secondRightCriticalEnergy G c o hBR hwR u V hpositiveR hrR t := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _=>
    Finset.sum_le_sum (s := Finset.univ) (fun b _=>
      relative_energy_le G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR χ t ht a b))
  simpa only [leftRelativeEnergy,rightRelativeEnergy,
    GeometricOpenRelativeCurvatureOverlap.secondDerivativeCriticalEnergy,
    GeometricOpenRelativeCurvatureOverlap.secondLeftCriticalEnergy,
    GeometricOpenRelativeCurvatureOverlap.secondRightCriticalEnergy,
    Finset.sum_add_distrib,←Finset.mul_sum] using hs

end
end YangMillsUniqueness.Geometry.GeometricWeightedRelativeCurvatureOverlap
