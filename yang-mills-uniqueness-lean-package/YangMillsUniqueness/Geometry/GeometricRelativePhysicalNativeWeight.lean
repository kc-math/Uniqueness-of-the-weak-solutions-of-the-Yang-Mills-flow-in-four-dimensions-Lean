import YangMillsUniqueness.Geometry.GeometricNativeDerivativeCoveredComparison
import YangMillsUniqueness.Geometry.GeometricFirstEnergyNativeRemainders

/-! The SAME forward physical bound retains Dphi and metric energy, while
the genuine normalized value/connection CLMs construct its native L1 weight. -/
namespace YangMillsUniqueness.Geometry.GeometricRelativePhysicalNativeWeight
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
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
  (w : C2ChartCoefficients.Window2)
local notation "hpV" => GeometricPointDataRelativeDerivativeDissipation.positiveV G c u v hT cap D orbitU orbitV
local notation "CD" => GeometricRelativeCutoffDissipation.dissipationConstant G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right D.datum
local notation "CV" => GeometricRelativeCutoffDissipation.curvatureConstant G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right D.datum
local notation "CB" => GeometricRelativeCutoffDissipation.connectionConstant G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right D.datum
local notation "VC" => GeometricFirstEnergyNativeRemainders.valueConstant G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right D.datum
local notation "CO" => GeometricFirstEnergyNativeRemainders.connectionOperator G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right D.datum
local notation "CC" => GeometricFirstEnergyNativeRemainders.connectionConstant
local notation "Kψ" => GeometricLocalizedRelativeHodge.secondCriticalEnergy G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right D.datum hpV D.ball.positive
local notation "N" => GeometricFirstEnergyNativeRemainders.nativeEnergy G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right
local notation "Ev" => GeometricLocalizedRelativeHodge.valueEnergy G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right D.datum
local notation "Bδ" => GeometricLocalizedHodgeTime.connectionCoefficient G c D.ball.index D.ball.inside
  u v D.pair.left D.pair.right D.datum hpV D.ball.positive
local notation "RC" => GeometricPointDataRelativeDerivativeDissipation.relativeConstant (rank := rank) w

def dissipationConstant : ℝ := RC*CD

def nativeWeight (t : ℝ) : ℝ := RC*(CV*VC+CB*‖CO‖^2*CC*Kψ t)

theorem dissipationConstant_nonneg : 0≤dissipationConstant G c u v hT cap D w :=
  mul_nonneg (GeometricPointDataRelativeDerivativeDissipation.relativeConstant_nonneg w)
    (GeometricRelativeCutoffDissipation.dissipationConstant_pos G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right D.datum).le

theorem nativeWeight_nonneg (t : ℝ) : 0≤nativeWeight G c u v hT cap orbitU orbitV D w t := by
  have hRC := GeometricPointDataRelativeDerivativeDissipation.relativeConstant_nonneg (rank := rank) w
  have hCV := (GeometricRelativeCutoffDissipation.curvatureConstant_pos G c D.ball.index D.ball.inside
    u v D.pair.left D.pair.right D.datum).le
  have hCB := GeometricRelativeCutoffDissipation.connectionConstant_nonneg G c D.ball.index D.ball.inside
    u v D.pair.left D.pair.right D.datum
  have hK : 0≤Kψ t := by
    change 0≤∑ j : Fin 4,∑ k : Fin 4,‖_‖^2
    exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  unfold nativeWeight GeometricFirstEnergyNativeRemainders.valueConstant
    GeometricFirstEnergyNativeRemainders.connectionConstant
  positivity

theorem nativeWeight_integrable :
    IntegrableOn (nativeWeight G c u v hT cap orbitU orbitV D w) (Icc 0 T) volume :=
  ((integrableOn_const (measure_Icc_lt_top.ne)).add
    ((GeometricLocalizedHodgeTime.secondCriticalEnergy_integrable G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right D.datum hpV D.ball.positive).const_mul _)).const_mul _

theorem pointDataBound_le {t : ℝ} (ht : t∈Ioc 0 T) :
    GeometricNativeDerivativeCoveredComparison.pointDataBound G c u v hT cap orbitU orbitV D w t≤
      dissipationConstant G c u v hT cap D w*
        GeometricPointDataRelativeDerivativeDissipation.dissipation G c u v hT cap D t+
      nativeWeight G c u v hT cap orbitU orbitV D w t*N t+
      GeometricPointDataRelativeDerivativeDissipation.metricConstant G c u v hT cap D w*
        GeometricPointDataCurvatureCoercivity.energy G c u v hT cap D t := by
  have hK : 0≤Kψ t := by
    change 0≤∑ j : Fin 4,∑ k : Fin 4,‖_‖^2
    exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hv := mul_le_mul_of_nonneg_left
    (GeometricFirstEnergyNativeRemainders.value_energy_le G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right D.datum ht)
    (GeometricRelativeCutoffDissipation.curvatureConstant_pos G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right D.datum).le
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (GeometricFirstEnergyNativeRemainders.normalized_connection_sq_le G c D.ball.index D.ball.inside
        u v D.pair.left D.pair.right D.datum D.ball.positive t) hK)
    (GeometricRelativeCutoffDissipation.connectionConstant_nonneg G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right D.datum)
  have h := mul_le_mul_of_nonneg_left (add_le_add hv hb)
    (GeometricPointDataRelativeDerivativeDissipation.relativeConstant_nonneg (rank := rank) w)
  change RC*(CV*Ev t+CB*Bδ t)≤_ at h
  calc
    _=dissipationConstant G c u v hT cap D w*
        GeometricPointDataRelativeDerivativeDissipation.dissipation G c u v hT cap D t+
        RC*(CV*Ev t+CB*Bδ t)+
        GeometricPointDataRelativeDerivativeDissipation.metricConstant G c u v hT cap D w*
          GeometricPointDataCurvatureCoercivity.energy G c u v hT cap D t := by
      dsimp only [GeometricNativeDerivativeCoveredComparison.pointDataBound,dissipationConstant]
      ring
    _≤_ := (add_le_add_left (add_le_add_right h _) _).trans_eq (by
      dsimp only [nativeWeight]
      ring)

end
end YangMillsUniqueness.Geometry.GeometricRelativePhysicalNativeWeight
