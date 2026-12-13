import YangMillsUniqueness.Geometry.GeometricFiniteHodgeEnergy
import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceFields

/-! The SAME physical energy cutoff and metric energy control the actual
native cutoff curvature difference, including the opposite sign used
by the existing value-overlap owner. One Riemannian density is retained. -/
namespace YangMillsUniqueness.Geometry.GeometricPointDataCurvatureCoercivity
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
local notation "i" => D.ball.index
local notation "b" => chartAt Domain (CompactBundleCover.centers i) q
local notation "r" => D.ball.radius
local notation "hBU" => D.ball.inside
local notation "U" => D.pair.left
local notation "V" => D.pair.right
local notation "χ" => GeometricFiniteTemporalCutoffCover.PointData.cutoff G c D
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "d₁" => GeometricPhysicalHodgeCutoffData.datum G c i hBU u v U V D.datum

def coefficient : ℝ := (1/2 : ℝ)*((s).densityLower/(s).traceBound^2)

theorem coefficient_pos : 0<coefficient G c u v hT cap D :=
  MetricTensorCutoffEnergy.lower_coefficient_pos s

def energy (t : ℝ) : ℝ := GeometricPhysicalCurvatureMetricEnergy.energy G c i hBU u v U V d₁ t

def nativeCutoff (t : ℝ) : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)) :=
  SmoothBallMultiplier.multiply b r χ (χ).continuous
    (ConstructedGeneratorDifferenceFields.curvatureDifference U V t)

theorem nativeCutoff_eq_metric (t : ℝ) : nativeCutoff G c u v hT cap D t=
    GeometricPhysicalCurvatureMetricEnergy.native G c i hBU u v U V d₁ t := rfl

theorem native_cutoff_coercive (t : ℝ) :
    coefficient G c u v hT cap D*‖nativeCutoff G c u v hT cap D t‖^2≤energy G c u v hT cap D t :=
  (GeometricPhysicalCurvatureMetricEnergy.energy_bounds G c i hBU u v U V d₁ t).1

theorem norm_nativeCutoff_sq_le (t : ℝ) :
    ‖nativeCutoff G c u v hT cap D t‖^2≤(coefficient G c u v hT cap D)⁻¹*energy G c u v hT cap D t := by
  have h := native_cutoff_coercive G c u v hT cap D t
  have hc := coefficient_pos G c u v hT cap D
  have hd : ‖nativeCutoff G c u v hT cap D t‖^2≤energy G c u v hT cap D t/coefficient G c u v hT cap D :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using h)
  exact hd.trans_eq (by rw [div_eq_mul_inv,mul_comm])

def reverseNativeCutoff (t : ℝ) : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)) :=
  SmoothBallMultiplier.multiply b r χ (χ).continuous
    (ConstructedGeneratorDifferenceFields.curvatureDifference V U t)

theorem reverse_difference (t : ℝ) : ConstructedGeneratorDifferenceFields.curvatureDifference V U t=
    -ConstructedGeneratorDifferenceFields.curvatureDifference U V t := by
  unfold ConstructedGeneratorDifferenceFields.curvatureDifference
  abel

theorem reverseNativeCutoff_eq_neg (t : ℝ) : reverseNativeCutoff G c u v hT cap D t=
    -nativeCutoff G c u v hT cap D t := by
  unfold reverseNativeCutoff nativeCutoff
  rw [reverse_difference G c u v hT cap D t,map_neg]

theorem norm_reverseNativeCutoff_sq_le (t : ℝ) :
    ‖reverseNativeCutoff G c u v hT cap D t‖^2≤
      (coefficient G c u v hT cap D)⁻¹*energy G c u v hT cap D t := by
  rw [reverseNativeCutoff_eq_neg,norm_neg]
  exact norm_nativeCutoff_sq_le G c u v hT cap D t

variable {A : Type*} [Fintype A] (point : A→M)
  (data : ∀ a,GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap (point a))

omit [Fintype A] in
theorem energy_eq_local (a : A) (t : ℝ) : energy G c u v hT cap (data a) t=
    GeometricFiniteHodgeEnergy.localEnergy G c u v hT cap point data a t := rfl

theorem energy_le_sum (a : A) (t : ℝ) : energy G c u v hT cap (data a) t≤
    GeometricFiniteHodgeEnergy.energy G c u v hT cap point data t := by
  rw [energy_eq_local]
  exact Finset.single_le_sum (fun j _=>GeometricFiniteHodgeEnergy.localEnergy_nonneg G c u v hT cap point data j t)
    (Finset.mem_univ a)

end
end YangMillsUniqueness.Geometry.GeometricPointDataCurvatureCoercivity
