import YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureCriticalBound
import YangMillsUniqueness.Geometry.NodeIntrinsicCoordinateCriticalBound
import YangMillsUniqueness.Geometry.GeometricArbitraryBallCurvatureEnergy
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureChartTime

/-! The SAME actual common-chart coordinate derivative critical energy is
controlled by full intrinsic first/second curvature and native curvature.
Both Gamma slots are retained; no coordinate-second/dGamma bound is used. -/
namespace YangMillsUniqueness.Geometry.GeometricCommonChartCriticalEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
local notation "S" => (SmoothBallSobolev.smoothConstant : ℝ)

section Constants
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
local notation "Γ" => NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s

def curvatureMultiplier : ℝ := 1+6144*Γ^2

def firstConstant (r : ℝ) : ℝ := 24*S^2*curvatureMultiplier (rank := rank) s+
  36*S^2*((NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) s)^2+4/r^2)
def secondConstant : ℝ := 36*S^2
def nativeConstant (r : ℝ) : ℝ := 8*S^2*curvatureMultiplier (rank := rank) s*(6144*Γ^2+(2/r)^2)

def firstGlobalConstant (r : ℝ) : ℝ := firstConstant (rank := rank) s r*(s.traceBound^3/s.densityLower)
def secondGlobalConstant : ℝ := secondConstant*(s.traceBound^4/s.densityLower)

theorem constants_nonneg (r : ℝ) :
    0≤curvatureMultiplier (rank := rank) s ∧ 0≤firstConstant (rank := rank) s r ∧
      0≤secondConstant ∧ 0≤nativeConstant (rank := rank) s r := by
  unfold firstConstant secondConstant nativeConstant curvatureMultiplier
  refine ⟨?_,?_,?_,?_⟩ <;> positivity

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem globalConstants_nonneg (r : ℝ) :
    0≤firstGlobalConstant (rank := rank) s r ∧ 0≤secondGlobalConstant s := by
  exact ⟨mul_nonneg (constants_nonneg (rank := rank) s r).2.1
      (div_nonneg (pow_nonneg s.traceBound_pos.le 3) s.densityLower_pos.le),
    mul_nonneg (constants_nonneg (rank := rank) s r).2.2.1
      (div_nonneg (pow_nonneg s.traceBound_pos.le 4) s.densityLower_pos.le)⟩
end Constants

section Constructed
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (Q : NodeSource (O.node t))
local notation "μ" => domainMeasure (ball b r)

include ht in
theorem curvatureCritical_eq (i j : Fin 4) :
    ConstructedCurvatureGradientFields.critical O hpositive hr i j t=
      NodeIntrinsicCurvatureDerivative.curvatureFour (O.node t) Q.gauge Q.image Q.smooth Q.equation hr i j := by
  have hc := ConstructedCurvatureGradientFields.critical_at O hpositive hr (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) i j
  simp only [ConstructedPositiveCurvatureRegularity.component,projIcc_of_mem hT.le t.property] at hc
  apply Lp.ext
  exact hc.trans (NodeIntrinsicCurvatureDerivative.curvatureFour_ae (O.node t) Q.gauge Q.image Q.smooth Q.equation hr i j).symm

include ht in
theorem coordinateCritical_eq (i j k : Fin 4) :
    ConstructedHigherCurvatureMeasurability.critical O hpositive hr i j k t=
      NodeHigherCovariantCurvatureRegularity.critical (O.node t) Q.gauge Q.image Q.smooth Q.equation hr i j k := by
  have hq : Q.gauge.gauged (O.node (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r Q.image Q.smooth := by
    rw [projIcc_of_mem hT.le t.property]
    exact Q.equation
  rw [ConstructedHigherCurvatureMeasurability.critical_at O hpositive hr (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)]
  simpa only [projIcc_of_mem hT.le t.property] using
    ConstructedHigherCovariantCurvatureRegularity.critical_eq_source O hpositive hr
      (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) i j k Q.gauge Q.image Q.smooth hq

include ht in
theorem nativeCurvatureCriticalEnergy_eq :
    ConstructedHigherCurvatureChartTime.nativeCriticalEnergy O hpositive hr t=
      NodeIntrinsicCurvatureCriticalBound.criticalEnergy (O.node t) Q.gauge Q.image Q.smooth Q.equation hr := by
  simp only [ConstructedHigherCurvatureChartTime.nativeCriticalEnergy,NodeIntrinsicCurvatureCriticalBound.criticalEnergy,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    congrArg (fun q => ‖q‖^2) (curvatureCritical_eq O hpositive hr t ht Q i j)))

include ht in
theorem nativeCoordinateCriticalEnergy_eq :
    ConstructedHigherCurvatureMeasurability.criticalEnergy O hpositive hr t=
      NodeIntrinsicCoordinateCriticalBound.coordinateCriticalEnergy (O.node t) Q.gauge Q.image Q.smooth Q.equation hr := by
  simp only [ConstructedHigherCurvatureMeasurability.criticalEnergy,NodeIntrinsicCoordinateCriticalBound.coordinateCriticalEnergy,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
    congrArg (fun q => ‖q‖^2) (coordinateCritical_eq O hpositive hr t ht Q i j k))))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U)
  (w : C2ChartCoefficients.Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hImage : w.toWindow.image⊆ball b r)

local notation "Y" => NodeIntrinsicCriticalSobolev.firstEnergy s hBU (O.node t) Q.gauge Q.image Q.smooth
local notation "Z" => NodeIntrinsicCriticalSobolev.secondEnergy s hBU (O.node t) Q.gauge Q.image Q.smooth
local notation "EM" => NodeIntrinsicCriticalSobolev.criticalEnergy s hBU (O.node t) Q.gauge Q.image Q.smooth Q.equation hr
local notation "EF" => NodeIntrinsicCurvatureCriticalBound.criticalEnergy (O.node t) Q.gauge Q.image Q.smooth Q.equation hr
local notation "EC" => NodeIntrinsicCoordinateCriticalBound.coordinateCriticalEnergy (O.node t) Q.gauge Q.image Q.smooth Q.equation hr
local notation "Γ" => NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s
local notation "Cchart" => ConstructedHigherCurvatureChartTime.chartConstant (rank := rank) w

include ht in
theorem energy_le_intrinsic (hρ : ρ≤UniformSmoothCoulombBall.rho rank) :
    ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage t≤
      Cchart*(firstConstant (rank := rank) s r*Y+secondConstant*Z+
        nativeConstant (rank := rank) s r*‖(O.node t).connection.curvature‖^2) := by
  have hP := (O.small t).trans hρ
  have hF := NodeIntrinsicCurvatureCriticalBound.criticalEnergy_le_native (O.node t)
    Q.gauge Q.image Q.smooth Q.equation hr s hBU hP
  have hC := NodeIntrinsicCoordinateCriticalBound.coordinateCriticalEnergy_le_intrinsic
    (O.node t) Q.gauge Q.image Q.smooth Q.equation hr s hBU
  change EC≤3*EM+6144*Γ^2*EF at hC
  have hM := NodeIntrinsicCriticalSobolev.criticalEnergy_le_uniform s hBU (O.node t)
    Q.gauge Q.image Q.smooth Q.equation hr hP
  have hsum : EF+EC≤curvatureMultiplier (rank := rank) s*EF+3*EM := by
    unfold curvatureMultiplier
    linarith only [hC]
  have hhigh : curvatureMultiplier (rank := rank) s*EF+3*EM≤
      curvatureMultiplier (rank := rank) s*
        (8*S^2*(3*Y+(6144*Γ^2+(2/r)^2)*‖(O.node t).connection.curvature‖^2))+
      3*(12*S^2*(Z+((NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) s)^2+4/r^2)*Y)) :=
    add_le_add (mul_le_mul_of_nonneg_left hF (constants_nonneg (rank := rank) s r).1)
      (mul_le_mul_of_nonneg_left hM (by norm_num))
  have h := ConstructedHigherCurvatureChartTime.energy_le O hpositive hr w hSmooth hImage t
  rw [nativeCurvatureCriticalEnergy_eq O hpositive hr t ht Q,
    nativeCoordinateCriticalEnergy_eq O hpositive hr t ht Q] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hsum.trans hhigh)
    (ConstructedHigherCurvatureChartTime.chartConstant_nonneg (rank := rank) w)).trans_eq (by
      unfold firstConstant secondConstant nativeConstant
      ring))

end Constructed

section Geometric
open CocycleWeakFlowSetting
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (k : Bool) (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU
    (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) hT P₀)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) t))
  (hr : 0<r) (w : C2ChartCoefficients.Window2)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hImage : w.toWindow.image⊆ball b r)
local notation "s₀" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i
local notation "Yg" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV k
local notation "Zg" => GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV k

/-- An actual SAME-flow output on ANY ball. Neither its ball nor its
chart is required to belong to the auxiliary net. -/
theorem energy_le_global_of_orbits (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ConstructedHigherCurvatureChartTime.energy O hpositive hr w hSmooth hImage t≤
      ConstructedHigherCurvatureChartTime.chartConstant (rank := rank) w*
        (firstGlobalConstant (rank := rank) s₀ r*Yg t+secondGlobalConstant s₀*Zg t+
          nativeConstant (rank := rank) s₀ r*‖(O.node t).connection.curvature‖^2) := by
  let Q := GeometricArbitraryBallCurvatureEnergy.retainedSource G c u v hT orbitU orbitV k i hBU O t ht
  have he := energy_le_intrinsic O hpositive hr t ht Q s₀ hBU w hSmooth hImage (le_refl _)
  have hY := GeometricArbitraryBallCurvatureEnergy.first_critical_energy_le_global_of_orbits
    G c δ hδ u v hT orbitU orbitV k i hBU O hr t ht Q
  have hZ := GeometricArbitraryBallCurvatureEnergy.second_critical_energy_le_global_of_orbits
    G c δ hδ u v hT orbitU orbitV k i hBU O hr t ht Q
  have hy : NodeIntrinsicCriticalSobolev.firstEnergy s₀ hBU (O.node t) Q.gauge Q.image Q.smooth≤
      ((s₀).traceBound^3/(s₀).densityLower)*Yg t := by
    simpa only [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,
      dite_eq_left (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)] using hY
  have hz : NodeIntrinsicCriticalSobolev.secondEnergy s₀ hBU (O.node t) Q.gauge Q.image Q.smooth≤
      ((s₀).traceBound^4/(s₀).densityLower)*Zg t := by
    simpa only [GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy,
      dite_eq_left (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)] using hZ
  apply he.trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_left hy (constants_nonneg (rank := rank) s₀ r).2.1)
      (mul_le_mul_of_nonneg_left hz (constants_nonneg (rank := rank) s₀ r).2.2.1)) _)
      (ConstructedHigherCurvatureChartTime.chartConstant_nonneg (rank := rank) w)).trans_eq
  unfold firstGlobalConstant secondGlobalConstant
  ring

end Geometric
end
end YangMillsUniqueness.Geometry.GeometricCommonChartCriticalEstimate
