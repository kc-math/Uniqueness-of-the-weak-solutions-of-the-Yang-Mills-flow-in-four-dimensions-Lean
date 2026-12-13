import YangMillsUniqueness.Geometry.GeometricWeightedFirstEnergySquare
import YangMillsUniqueness.Geometry.GeometricCurvatureCriticalTime
import YangMillsUniqueness.Geometry.GeometricChartConnectionCurvatureError

/-! Actual weighted products of curvature-critical coefficients on
arbitrary original balls for the SAME second flow. All majorants and
time bounds come from actual global first energy and native curvature. -/
namespace YangMillsUniqueness.Geometry.GeometricWeightedCriticalProduct
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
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
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
local notation "parents" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "δ" => UniformParentCurvatureReactionThreshold.delta G c
local notation "hδ" => UniformParentCurvatureReactionThreshold.delta_pos G c
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV true
local notation "S" => (SmoothBallSobolev.smoothConstant : ℝ)

def firstConstant (i : Index G c) : ℝ :=
  8*S^2*(3*((parents i).traceBound^3/(parents i).densityLower))

def curvatureConstant (i : Index G c) (r : ℝ) : ℝ :=
  8*S^2*(6144*(NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) (parents i))^2+(2/r)^2)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem constants_nonneg (i : Index G c) (r : ℝ) :
    0≤firstConstant G c i ∧ 0≤curvatureConstant G c i r := by
  have ht := (parents i).traceBound_pos
  have hd := (parents i).densityLower_pos
  unfold firstConstant curvatureConstant
  constructor <;> positivity

variable (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U) {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  (hp : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r) (w : C2ChartCoefficients.Window2)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hw : w.toWindow.image⊆ball b r)
local notation "ED" => GeometricCurvatureCriticalTime.energy O hp hr w hSmooth hw
local notation "CW" => GeometricCurvatureCriticalTime.chartConstant (rank := rank) w
local notation "EF" => GeometricChartCriticalTimeIntegrable.originalCurvatureEnergy G c u v hT true i hBU
local notation "MF" => ‖GeometricPhysicalBallPath.curvaturePath G c i hBU v‖^2

include orbitU orbitV in
theorem energy_le_global (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ED t≤CW*(firstConstant G c i*Y t+curvatureConstant G c i r*EF t) := by
  have hN := GeometricCurvatureCriticalTime.native_energy_le_global G c u v hT orbitU orbitV true i hBU O hp hr t ht
  have he := (GeometricCurvatureCriticalTime.energy_le_native O hp hr w hSmooth hw t).trans
    (mul_le_mul_of_nonneg_left hN (GeometricCurvatureCriticalTime.chartConstant_nonneg w))
  exact he.trans_eq (by unfold GeometricCurvatureCriticalTime.nativeMajorant firstConstant curvatureConstant;ring)

theorem native_curvature_le_sup (t : ℝ) : EF t≤MF := by
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm _ _) 2

def weightedBound {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) : ℝ :=
  CW*(firstConstant G c i*GeometricWeightedFirstEnergySquare.bound G c u v hT orbitU orbitV hJoint true hτ0 hτT+
    curvatureConstant G c i r*τ*MF)

theorem weightedBound_nonneg {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    0≤weightedBound G c u v hT orbitU orbitV hJoint i hBU w hτ0 hτT := by
  obtain ⟨hA,hB⟩ := constants_nonneg G c i r
  have hw := GeometricCurvatureCriticalTime.chartConstant_nonneg (rank := rank) w
  have hb := (GeometricWeightedFirstEnergySquare.bound_pos G c u v hT orbitU orbitV hJoint true hτ0 hτT).le
  unfold weightedBound
  positivity

theorem weighted_energy_le_bound {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) {t : ℝ} (ht : t∈Icc 0 τ) :
    t*ED t≤weightedBound G c u v hT orbitU orbitV hJoint i hBU w hτ0 hτT := by
  by_cases ht0 : t=0
  · subst t
    simpa only [zero_mul] using weightedBound_nonneg G c u v hT orbitU orbitV hJoint i hBU w hτ0 hτT
  · have htp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let t₀ : Icc (0 : ℝ) T := ⟨t,ht.1,(ht.2.trans_lt hτT).le⟩
    have he := energy_le_global G c u v hT orbitU orbitV i hBU O hp hr w hSmooth hw t₀ htp
    have hY := GeometricWeightedFirstEnergySquare.weighted_first_le_bound G c u v hT orbitU orbitV hJoint δ hδ true hτ0 hτT ht
    have hEF : t*EF t≤τ*MF := (mul_le_mul_of_nonneg_left (native_curvature_le_sup G c u v hT i hBU t) ht.1).trans
      (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _))
    have hc := constants_nonneg G c i r
    calc
      _ ≤ t*(CW*(firstConstant G c i*Y t+curvatureConstant G c i r*EF t)) := mul_le_mul_of_nonneg_left he ht.1
      _ = CW*(firstConstant G c i*(t*Y t)+curvatureConstant G c i r*(t*EF t)) := by ring
      _ ≤ CW*(firstConstant G c i*GeometricWeightedFirstEnergySquare.bound G c u v hT orbitU orbitV hJoint true hτ0 hτT+
          curvatureConstant G c i r*(τ*MF)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hY hc.1)
          (mul_le_mul_of_nonneg_left hEF hc.2)) (GeometricCurvatureCriticalTime.chartConstant_nonneg w)
      _ = _ := by unfold weightedBound;ring

variable (j : Index G c) {b₂ : Domain} {r₂ : ℝ}
  (hB₂ : ball b₂ r₂⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U) {P₂ : DiscreteRelativeGenerator.Node G b₂ r₂}
  (O₂ : GeometricBallTemporalCoulomb.Output G c j hB₂ v hT P₂)
  (hp₂ : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b₂
    (GeometricPhysicalBallPath.connectionPath G c j hB₂ v t))
  (hr₂ : 0<r₂) (w₂ : C2ChartCoefficients.Window2)
  (hSmooth₂ : ContDiffOn ℝ (⊤ : ℕ∞) w₂.chart w₂.chart.source) (hw₂ : w₂.toWindow.image⊆ball b₂ r₂)
local notation "EJ" => GeometricCurvatureCriticalTime.energy O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂

include hJoint in
theorem weighted_critical_product_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*ED t*EJ t) (Icc 0 τ) volume := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := fun _ hx => ⟨hx.1,(hx.2.trans_lt hτT).le⟩
  have hJ := (GeometricCurvatureCriticalTime.energy_integrable G c u v hT orbitU orbitV true j hB₂ O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂).mono_set hsub
  have hm : StronglyMeasurable (fun t => t*ED t*EJ t) :=
    (stronglyMeasurable_id.mul (GeometricCurvatureCriticalTime.energy_stronglyMeasurable O hp hr w hSmooth hw)).mul
      (GeometricCurvatureCriticalTime.energy_stronglyMeasurable O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂)
  apply (hJ.const_mul (weightedBound G c u v hT orbitU orbitV hJoint i hBU w hτ0 hτT)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hD := GeometricCurvatureCriticalTime.energy_nonneg O hp hr w hSmooth hw t
  have hEJ := GeometricCurvatureCriticalTime.energy_nonneg O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂ t
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht.1 hD) hEJ)]
  exact mul_le_mul_of_nonneg_right (weighted_energy_le_bound G c u v hT orbitU orbitV hJoint i hBU O hp hr w hSmooth hw hτ0 hτT ht) hEJ

theorem weighted_critical_product_integral_le {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    (∫ t in Icc 0 τ,t*ED t*EJ t)≤
      weightedBound G c u v hT orbitU orbitV hJoint i hBU w hτ0 hτT*(∫ t in Icc 0 τ,EJ t) := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := fun _ hx => ⟨hx.1,(hx.2.trans_lt hτT).le⟩
  have hJ := (GeometricCurvatureCriticalTime.energy_integrable G c u v hT orbitU orbitV true j hB₂ O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂).mono_set hsub
  have hi := weighted_critical_product_integrable G c u v hT orbitU orbitV hJoint i hBU O hp hr w hSmooth hw j hB₂ O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂ hτ0 hτT
  calc
    _ ≤ ∫ t in Icc 0 τ,weightedBound G c u v hT orbitU orbitV hJoint i hBU w hτ0 hτT*EJ t := by
      apply integral_mono_ae hi (hJ.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_le_mul_of_nonneg_right
        (weighted_energy_le_bound G c u v hT orbitU orbitV hJoint i hBU O hp hr w hSmooth hw hτ0 hτT ht)
        (GeometricCurvatureCriticalTime.energy_nonneg O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂ t)
    _ = _ := integral_const_mul _ _

def connectionScale : ℝ :=
  64*CoulombBallSobolev.criticalConstant^2*(GeometricChartConnectionCurvatureError.pullConstant (rank := rank) w)^2

theorem connectionScale_nonneg : 0≤connectionScale (rank := rank) w := by unfold connectionScale;positivity

theorem connection_curvature_product_nonneg (t : ℝ) :
    0≤GeometricChartConnectionCurvatureError.coefficient O hp hr w hSmooth hw t*EJ t :=
  mul_nonneg (GeometricChartConnectionCurvatureError.coefficient_nonneg O hp hr w hSmooth hw t)
    (GeometricCurvatureCriticalTime.energy_nonneg O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂ t)

theorem connection_curvature_product_stronglyMeasurable :
    StronglyMeasurable (fun t => GeometricChartConnectionCurvatureError.coefficient O hp hr w hSmooth hw t*EJ t) := by
  have hD : StronglyMeasurable (GeometricChartConnectionCurvatureError.coefficient O hp hr w hSmooth hw) :=
    stronglyMeasurable_const.mul (GeometricCurvatureCriticalTime.energy_stronglyMeasurable O hp hr w hSmooth hw)
  exact hD.mul (GeometricCurvatureCriticalTime.energy_stronglyMeasurable O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂)

include hJoint in
theorem weighted_connection_curvature_product_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*GeometricChartConnectionCurvatureError.coefficient O hp hr w hSmooth hw t*EJ t)
      (Icc 0 τ) volume := by
  have hi := (weighted_critical_product_integrable G c u v hT orbitU orbitV hJoint i hBU O hp hr w hSmooth hw j hB₂ O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂ hτ0 hτT).const_mul
    (connectionScale (rank := rank) w)
  apply hi.congr
  exact Eventually.of_forall (fun t => by unfold GeometricChartConnectionCurvatureError.coefficient connectionScale;ring)

theorem weighted_connection_curvature_product_integral_le {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    (∫ t in Icc 0 τ,t*GeometricChartConnectionCurvatureError.coefficient O hp hr w hSmooth hw t*EJ t)≤
      connectionScale (rank := rank) w*weightedBound G c u v hT orbitU orbitV hJoint i hBU w hτ0 hτT*
        (∫ t in Icc 0 τ,EJ t) := by
  have hb := weighted_critical_product_integral_le G c u v hT orbitU orbitV hJoint i hBU O hp hr w hSmooth hw j hB₂ O₂ hp₂ hr₂ w₂ hSmooth₂ hw₂ hτ0 hτT
  calc
    _ = connectionScale (rank := rank) w*(∫ t in Icc 0 τ,t*ED t*EJ t) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => by unfold GeometricChartConnectionCurvatureError.coefficient connectionScale;ring)
    _ ≤ connectionScale (rank := rank) w*(weightedBound G c u v hT orbitU orbitV hJoint i hBU w hτ0 hτT*(∫ t in Icc 0 τ,EJ t)) :=
      mul_le_mul_of_nonneg_left hb (connectionScale_nonneg w)
    _ = _ := by ring

end
end YangMillsUniqueness.Geometry.GeometricWeightedCriticalProduct
