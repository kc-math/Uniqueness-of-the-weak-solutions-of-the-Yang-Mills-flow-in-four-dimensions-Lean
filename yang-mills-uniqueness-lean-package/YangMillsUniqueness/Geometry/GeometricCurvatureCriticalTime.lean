import YangMillsUniqueness.Geometry.GeometricChartCriticalTimeIntegrable
import YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstEnergyIntegrable

/-! Unweighted L1 of the SAME original-ball and common-chart curvature
critical energies, from actual first-curvature dissipation and continuous
original curvature. No weighted estimate is used as an unweighted bound. -/
namespace YangMillsUniqueness.Geometry.GeometricCurvatureCriticalTime
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence SmoothChartTwoFormCoefficients
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Chart
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hp : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (w : C2ChartCoefficients.Window2)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hw : w.toWindow.image⊆ball b r)

def energy (t : ℝ) : ℝ := ∑ a : Fin 4,∑ b : Fin 4,
  ‖ConstructedCurvatureSmoothChart.critical O hp hr w hSmooth hw t a b‖^2

def scalarBound (a b i j : Fin 4) : ℝ :=
  CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow (coefficient w a b i j)*
    NonlinearChartLp.pullBound w.toWindow 4

def chartConstant : ℝ := ∑ a : Fin 4,∑ b : Fin 4,∑ z : Fin 4×Fin 4,
  (scalarBound (rank := rank) w a b z.1 z.2)^2

theorem chartConstant_nonneg : 0≤chartConstant (rank := rank) w :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem energy_nonneg (t : ℝ) : 0≤energy O hp hr w hSmooth hw t :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem energy_stronglyMeasurable : StronglyMeasurable (energy O hp hr w hSmooth hw) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (a : Fin 4) _ =>
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun (b : Fin 4) _ =>
      (ConstructedCurvatureSmoothChart.critical_stronglyMeasurable O hp hr w hSmooth hw a b).norm.pow 2))

theorem energy_le_native (t : ℝ) : energy O hp hr w hSmooth hw t≤
    chartConstant (rank := rank) w*ConstructedHigherCurvatureChartTime.nativeCriticalEnergy O hp hr t := by
  have hc (a b : Fin 4) : ‖ConstructedCurvatureSmoothChart.critical O hp hr w hSmooth hw t a b‖^2≤
      (∑ z : Fin 4×Fin 4,(scalarBound (rank := rank) w a b z.1 z.2)^2)*
        ConstructedHigherCurvatureChartTime.nativeCriticalEnergy O hp hr t := by
    have hn := SmoothChartTwoFormH1.norm_values_le w hSmooth hw 4 (by norm_num)
      (fun i j => ConstructedCurvatureGradientFields.critical O hp hr i j t) a b
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z : Fin 4×Fin 4 => scalarBound (rank := rank) w a b z.1 z.2)
      (fun z : Fin 4×Fin 4 => ‖ConstructedCurvatureGradientFields.critical O hp hr z.1 z.2 t‖)
    exact hs.trans hcs
  have he := Finset.sum_le_sum (s := Finset.univ) (fun a _ => Finset.sum_le_sum (s := Finset.univ) (fun b _ => hc a b))
  simpa only [energy,chartConstant,←Finset.sum_mul] using he
end Chart

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (k : Bool) (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) hT P₀)
  (hp : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU (GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v k) t))
  (hr : 0<r)
local notation "s₀" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i
local notation "δ" => UniformParentCurvatureReactionThreshold.delta G c
local notation "hδ" => UniformParentCurvatureReactionThreshold.delta_pos G c
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV k
local notation "EF" => GeometricChartCriticalTimeIntegrable.originalCurvatureEnergy G c u v hT k i hBU
local notation "S" => (SmoothBallSobolev.smoothConstant : ℝ)
local notation "Γ" => NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s₀

def nativeMajorant (t : ℝ) : ℝ :=
  8*S^2*(3*((s₀).traceBound^3/(s₀).densityLower)*Y t+(6144*Γ^2+(2/r)^2)*EF t)

theorem native_energy_le_global (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ConstructedHigherCurvatureChartTime.nativeCriticalEnergy O hp hr t≤
      nativeMajorant G c u v hT orbitU orbitV k i hBU t := by
  let Q := GeometricArbitraryBallCurvatureEnergy.retainedSource G c u v hT orbitU orbitV k i hBU O t ht
  have hF := NodeIntrinsicCurvatureCriticalBound.criticalEnergy_le_native (O.node t)
    Q.gauge Q.image Q.smooth Q.equation hr s₀ hBU (O.small t)
  rw [←GeometricCommonChartCriticalEstimate.nativeCurvatureCriticalEnergy_eq O hp hr t ht Q] at hF
  have hY := GeometricArbitraryBallCurvatureEnergy.first_critical_energy_le_global_of_orbits
    G c δ hδ u v hT orbitU orbitV k i hBU O hr t ht Q
  have hy : NodeIntrinsicCriticalSobolev.firstEnergy s₀ hBU (O.node t) Q.gauge Q.image Q.smooth≤
      ((s₀).traceBound^3/(s₀).densityLower)*Y t := by
    simpa only [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,
      dite_eq_left (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)] using hY
  have he := hF.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hy (by norm_num)) _) (by positivity))
  rw [GeometricChartCriticalTimeIntegrable.node_curvature_norm_sq G c u v hT k i hBU O t] at he
  exact he.trans_eq (by unfold nativeMajorant;ring)

theorem nativeMajorant_integrable :
    IntegrableOn (nativeMajorant G c u v hT orbitU orbitV k i hBU) (Icc 0 T) volume :=
  (((GeometricAuxiliaryFirstEnergyIntegrable.globalFirstEnergy_integrable G c u v hT orbitU orbitV δ hδ k).const_mul _).add
    ((GeometricChartCriticalTimeIntegrable.originalCurvatureEnergy_continuous G c u v hT k i hBU).integrableOn_Icc.const_mul _)).const_mul _

theorem native_energy_stronglyMeasurable :
    StronglyMeasurable (ConstructedHigherCurvatureChartTime.nativeCriticalEnergy O hp hr) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (a : Fin 4×Fin 4) _ =>
    (ConstructedCurvatureGradientFields.critical_stronglyMeasurable O hp hr a.1 a.2).norm.pow 2)

include orbitU orbitV in
theorem native_energy_integrable :
    IntegrableOn (ConstructedHigherCurvatureChartTime.nativeCriticalEnergy O hp hr) (Icc 0 T) volume := by
  apply (nativeMajorant_integrable G c u v hT orbitU orbitV k i hBU).mono'
    (native_energy_stronglyMeasurable G c u v hT k i hBU O hp hr).aestronglyMeasurable
  filter_upwards [UniformParentWeightedCurvatureEstimate.ae_mem_positive_prefix T] with t ht
  have he := native_energy_le_global G c u v hT orbitU orbitV k i hBU O hp hr
    ⟨t,ht.1.le,ht.2.le⟩ ht.1
  change ‖ConstructedHigherCurvatureChartTime.nativeCriticalEnergy O hp hr t‖≤_
  rw [Real.norm_of_nonneg (show 0≤ConstructedHigherCurvatureChartTime.nativeCriticalEnergy O hp hr t by
    unfold ConstructedHigherCurvatureChartTime.nativeCriticalEnergy
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact he

variable (w : C2ChartCoefficients.Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hw : w.toWindow.image⊆ball b r)

include orbitU orbitV in
theorem energy_integrable : IntegrableOn (energy O hp hr w hSmooth hw) (Icc 0 T) volume := by
  apply ((native_energy_integrable G c u v hT orbitU orbitV k i hBU O hp hr).const_mul
    (chartConstant (rank := rank) w)).mono' (energy_stronglyMeasurable O hp hr w hSmooth hw).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    rw [Real.norm_of_nonneg (energy_nonneg O hp hr w hSmooth hw t)]
    exact energy_le_native O hp hr w hSmooth hw t)

end
end YangMillsUniqueness.Geometry.GeometricCurvatureCriticalTime
