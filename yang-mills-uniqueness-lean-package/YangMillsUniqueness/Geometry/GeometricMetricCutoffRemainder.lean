import YangMillsUniqueness.Geometry.MetricCutoffFluxOperator
import YangMillsUniqueness.Geometry.MetricForcingRemainderYoung
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureForcingDissipation
import YangMillsUniqueness.Analysis.CompactTimeBilinear
import YangMillsUniqueness.Analysis.ConstructedCurvatureNativeRepresentatives

/-! The SAME differentiated-cutoff forcing remainder has a constructed
native L2 time field, an actual L2 pairing and a genuine time-integrable
Young bound. Its unlocalized curvature factor is retained for later
cover transfer; no division by the cutoff or forcing derivative is used. -/
namespace YangMillsUniqueness.Geometry.GeometricMetricCutoffRemainder
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open NativeCurvatureDualPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private theorem transfer_ae {E : Type*} {μ ν : Measure ℝ} {f g : ℝ → E}
    (hμ : μ=ν) (he : f =ᵐ[μ] g) : f =ᵐ[ν] g := by cases hμ;exact he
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

local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d
local notation "parent" => CompactBundleCover.patches i
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "Fδ" => GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V
local notation "fδ" => GeometricPhysicalCurvatureForcingDissipation.forcingDifference G c i hBU u v U V
local notation "X" => GeometricPhysicalCurvatureForcingDissipation.localForcing G c i hBU u v U V d
local notation "D" => GeometricPhysicalCurvatureForcingDissipation.dissipation G c i hBU u v U V d
local notation "cut" => GeometricPhysicalCurvatureForcingDissipation.cutoffError G c i hBU u v U V d
local notation "c₁" => (IntrinsicMetricPatch.Patch.densityLower (GeometricBallSmoothEquation.patch G c i hBU)/
  IntrinsicMetricPatch.Patch.traceBound (GeometricBallSmoothEquation.patch G c i hBU))
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def field (t : ℝ) : NativeOne rank b r := MetricCutoffFluxOperator.operator parent hBU χ (Fδ t)

def remainder (t : ℝ) : ℝ := inner ℝ (X t) (field G c i hBU u v U V d t)

theorem continuous_field : Continuous (field G c i hBU u v U V d) :=
  (MetricCutoffFluxOperator.operator parent hBU χ).continuous.comp
    (GeometricCurvatureTestTimeEvolution.continuous_difference G c i hBU u v U V)

theorem field_memLp : MemLp (field G c i hBU u v U V d) 2 ν :=
  CompactTimeBilinear.continuous_memLp _ (continuous_field G c i hBU u v U V d)

theorem remainder_integrable : IntegrableOn (remainder G c i hBU u v U V d) (Icc 0 T) :=
  CompactTimeBilinear.inner_integrable _ _
    (GeometricPhysicalCurvatureForcingDissipation.localForcing_memLp G c i hBU u v U V d)
    (field_memLp G c i hBU u v U V d)

theorem cutoff_eq_remainder {t : ℝ} (ht : t∈Ioc 0 T) : cut t=remainder G c i hBU u v U V d t := by
  have hF : (fun i k => ConstructedCovariantCurvatureDifference.value U V i k t)=
      (fun i k => CurvatureScalarTestForms.tensorCoefficient b r i k (Fδ t)) := by
    funext j k
    dsimp only [ConstructedCovariantCurvatureDifference.value]
    rw [ConstructedCurvatureNativeRepresentatives.value_eq_component U ht j k,
      ConstructedCurvatureNativeRepresentatives.value_eq_component V ht j k]
    exact (map_sub (CurvatureScalarTestForms.tensorCoefficient (rank := rank) b r j k) _ _).symm
  unfold GeometricPhysicalCurvatureForcingDissipation.cutoffError
  rw [hF]
  exact MetricCutoffFluxOperator.cutoff_eq_inner parent hBU χ (Fδ t) (fδ t)

theorem cutoff_remainder_ae : cut =ᵐ[ν] remainder G c i hBU u v U V d := by
  have he : cut =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] remainder G c i hBU u v U V d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact cutoff_eq_remainder G c i hBU u v U V d ⟨ht.1,ht.2.le⟩
  exact transfer_ae (Measure.restrict_congr_set Ioo_ae_eq_Icc) he

theorem cutoff_integrable : IntegrableOn cut (Icc 0 T) :=
  (remainder_integrable G c i hBU u v U V d).congr (cutoff_remainder_ae G c i hBU u v U V d).symm

def constant : ℝ := (4*‖MetricCutoffFluxOperator.operator (rank := rank) parent hBU χ‖^2)/c₁

theorem constant_nonneg : 0≤constant G c i hBU u v U V d := by
  unfold constant
  exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_pos (s).densityLower_pos (s).traceBound_pos).le

theorem remainder_young {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    4*‖remainder G c i hBU u v U V d t‖≤ε*D t+(constant G c i hBU u v U V d/ε)*‖Fδ t‖^2 := by
  have hb := MetricForcingRemainderYoung.pairing_young s hε (by norm_num : (0 : ℝ)≤4)
    (X t) (field G c i hBU u v U V d t)
  have hY : ‖field G c i hBU u v U V d t‖^2≤‖MetricCutoffFluxOperator.operator (rank := rank) parent hBU χ‖^2*‖Fδ t‖^2 := by
    have hn := (MetricCutoffFluxOperator.operator parent hBU χ).le_opNorm (Fδ t)
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn).trans_eq (mul_pow _ _ _)
  have hc : 0<c₁ := div_pos (s).densityLower_pos (s).traceBound_pos
  apply hb.trans
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hY (by positivity)) _).trans_eq
  dsimp only [constant]
  change ε*D t+_=ε*D t+_
  field_simp [ne_of_gt hε,ne_of_gt hc]

theorem cutoff_young {ε : ℝ} (hε : 0<ε) : ∀ᵐ t ∂ν,
    4*‖cut t‖≤ε*D t+(constant G c i hBU u v U V d/ε)*‖Fδ t‖^2 := by
  filter_upwards [cutoff_remainder_ae G c i hBU u v U V d] with t he
  rw [he]
  exact remainder_young G c i hBU u v U V d hε t

theorem native_energy_integrable : IntegrableOn (fun t => ‖Fδ t‖^2) (Icc 0 T) :=
  ((GeometricCurvatureTestTimeEvolution.continuous_difference G c i hBU u v U V).norm.pow 2).integrableOn_Icc

theorem integrated_cutoff_young {ε : ℝ} (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    4*(∫ τ in Icc 0 t,‖cut τ‖)≤ε*(∫ τ in Icc 0 t,D τ)+
      (constant G c i hBU u v U V d/ε)*∫ τ in Icc 0 t,‖Fδ τ‖^2 := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hC := ((cutoff_integrable G c i hBU u v U V d).mono_set hs).norm
  have hD := (GeometricPhysicalCurvatureForcingDissipation.dissipation_integrable G c i hBU u v U V d).mono_set hs
  have hF := (native_energy_integrable G c i hBU u v U V).mono_set hs
  have he := integral_mono_ae (hC.const_mul 4) ((hD.const_mul ε).add
    (hF.const_mul (constant G c i hBU u v U V d/ε)))
      (ae_restrict_of_ae_restrict_of_subset hs (cutoff_young G c i hBU u v U V d hε))
  simpa only [Pi.add_apply,integral_add (hD.const_mul ε) (hF.const_mul (constant G c i hBU u v U V d/ε)),integral_const_mul] using he

end
end YangMillsUniqueness.Geometry.GeometricMetricCutoffRemainder
