import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureGeneratorEnergy
import YangMillsUniqueness.Geometry.GeometricNestedCurvatureCutoff
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureCriticalLocal
import YangMillsUniqueness.Spatial.CurvatureGeneratorResidualEstimate
import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceFields

/-! The remaining temporal-generator reaction for the SAME actual
common-cutoff curvature energy is controlled by an arbitrarily small
multiple of the actual generator-gradient energy plus a genuinely L1
coefficient times that SAME curvature energy. The coefficient is built
from a larger actual cutoff of the second curvature, not supplied. -/
namespace YangMillsUniqueness.Geometry.GeometricCurvatureGeneratorResidual
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private theorem transfer_eventually {μ ν : Measure ℝ} {P : ℝ → Prop}
    (hμ : μ=ν) (h : ∀ᵐ t ∂μ,P t) : ∀ᵐ t ∂ν,P t := by cases hμ;exact h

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
  (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)


local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d
local notation "hχU" => GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d
local notation "hχV" => GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d
local notation "η" => GeometricNestedCurvatureCutoff.outer G c i hBU u v U V d
local notation "hηV" => GeometricNestedCurvatureCutoff.support_right G c i hBU u v U V d
local notation "C" => GeometricPhysicalCurvatureDifferenceLocal.curvature G c i hBU u v U V χ
local notation "P" => GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "F₁" => fun (j k : Fin 4) (t : ℝ) => CurvatureScalarTestForms.tensorCoefficient b r j k
  (ConstructedCurvatureTestTimePrimitive.curvature U t)
local notation "F₂" => fun (j k : Fin 4) (t : ℝ) => CurvatureScalarTestForms.tensorCoefficient b r j k
  (ConstructedCurvatureTestTimePrimitive.curvature V t)

def curvatureFour (j k : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)) :=
  GeometricPhysicalCurvatureCriticalLocal.path G c i hBU v V d η hηV hpositiveV hr j k t

def coefficient (j k : Fin 4) (t : ℝ) : ℝ := ‖curvatureFour G c i hBU u v U V d hpositiveV hr j k t‖^2

def energy (j k : Fin 4) (t : ℝ) : ℝ := ‖C j k t‖^2

def reaction (j k : Fin 4) (t : ℝ) : ℝ :=
  GeometricPhysicalCurvatureGeneratorEnergy.residualPair G c i hBU u v U V χ j k t

theorem continuous_energy (j k : Fin 4) : Continuous (energy G c i hBU u v U V d j k) :=
  (GeometricPhysicalCurvatureDifferenceLocal.continuous_curvature G c i hBU u v U V χ j k).norm.pow 2

theorem coefficient_nonneg (j k : Fin 4) (t : ℝ) : 0≤coefficient G c i hBU u v U V d hpositiveV hr j k t := sq_nonneg _

theorem coefficient_integrable (j k : Fin 4) :
    IntegrableOn (coefficient G c i hBU u v U V d hpositiveV hr j k) (Icc 0 T) :=
  GeometricPhysicalCurvatureCriticalLocal.norm_squared_integrable G c i hBU v V d η hηV hpositiveV hr j k

include hpositiveU hpositiveV hr in
theorem reaction_integrable (j k : Fin 4) : IntegrableOn (reaction G c i hBU u v U V d j k) (Icc 0 T) :=
  GeometricPhysicalCurvatureGeneratorEnergy.integrable_residualPair G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr j k

theorem weighted_curvatureFour {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    (fun x => χ x • curvatureFour G c i hBU u v U V d hpositiveV hr j k t x) =ᵐ[
      domainMeasure (ball b r)] fun x => χ x • F₂ j k t x := by
  filter_upwards [GeometricPhysicalCurvatureCriticalLocal.value_path_native G c i hBU v V d η hηV hpositiveV hr ht j k] with x hx
  exact (congrArg (fun p : MatrixFiber rank => χ x • p) hx).trans (by
    rw [smul_smul,GeometricNestedCurvatureCutoff.weighted_one G c i hBU u v U V d x])

include hpositiveU hpositiveV hr in
theorem reaction_young {ε : ℝ} (hε : 0<ε) (j k : Fin 4) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ‖reaction G c i hBU u v U V d j k t‖≤ε*‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2+
      ((17*(SmoothBallSobolev.smoothConstant : ℝ))^2/ε)*coefficient G c i hBU u v U V d hpositiveV hr j k t*
        energy G c i hBU u v U V d j k t := by
  have he : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖reaction G c i hBU u v U V d j k t‖≤ε*‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2+
        ((17*(SmoothBallSobolev.smoothConstant : ℝ))^2/ε)*coefficient G c i hBU u v U V d hpositiveV hr j k t*
          energy G c i hBU u v U V d j k t := by
    filter_upwards [ConstructedGeneratorDifferenceFields.critical_bound U V hr,
      self_mem_ae_restrict measurableSet_Ioo] with t hσ ht
    let Y := NativeSobolevCritical.two (rank := rank) b r (C j k t)
    have hY : Y =ᵐ[domainMeasure (ball b r)] fun x => χ x • (F₁ j k t x-F₂ j k t x) := by
      have hp := GeometricPhysicalCurvatureGeneratorEnergy.value_path_native G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr ⟨ht.1,ht.2.le⟩ j k
      rw [GeometricPhysicalCurvatureDifferenceLocal.value_path G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr ⟨ht.1,ht.2.le⟩ j k] at hp
      exact (NativeSobolevCritical.two_ae b r (C j k t)).trans hp
    have hb := CurvatureGeneratorResidualEstimate.residual_young b r χ (F₁ j k t) (F₂ j k t) Y
      (U.temporal.critical t) (V.temporal.critical t) (curvatureFour G c i hBU u v U V d hpositiveV hr j k t)
      hY (weighted_curvatureFour G c i hBU u v U V d hpositiveV hr ⟨ht.1,ht.2.le⟩ j k) hε
      (ConstructedGeneratorDifferenceFields.gradient U V t) hσ
    have hYn : ‖Y‖^2≤‖C j k t‖^2 := by
      nlinarith [NativeSobolevCritical.norm_two_le b r (C j k t),norm_nonneg Y,norm_nonneg (C j k t)]
    exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hYn (by positivity)) _)
  have hμ : volume.restrict (Ioo (0 : ℝ) T)=volume.restrict (Icc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  exact transfer_eventually hμ he

theorem gradient_squared_integrable : IntegrableOn
    (fun t => ‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2) (Icc (0 : ℝ) T) :=
  ((Lp.memLp U.temporal.spatial).sub (Lp.memLp V.temporal.spatial)).integrable_norm_pow (by decide : 2≠0)

theorem weighted_energy_integrable (j k : Fin 4) : IntegrableOn
    (fun t => coefficient G c i hBU u v U V d hpositiveV hr j k t*energy G c i hBU u v U V d j k t) (Icc 0 T) :=
  (coefficient_integrable G c i hBU u v U V d hpositiveV hr j k).mul_continuousOn
    (continuous_energy G c i hBU u v U V d j k).continuousOn isCompact_Icc

include hpositiveU hpositiveV hr in
theorem integrated_reaction_young {ε : ℝ} (hε : 0<ε) (j k : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ τ in Icc 0 t,‖reaction G c i hBU u v U V d j k τ‖)≤
      ε*(∫ τ in Icc 0 t,‖ConstructedGeneratorDifferenceFields.gradient U V τ‖^2)+
        ((17*(SmoothBallSobolev.smoothConstant : ℝ))^2/ε)*
          ∫ τ in Icc 0 t,coefficient G c i hBU u v U V d hpositiveV hr j k τ*energy G c i hBU u v U V d j k τ := by
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hRi := ((reaction_integrable G c i hBU u v U V d hpositiveU hpositiveV hr j k).mono_set hsub).norm
  have hGi := (gradient_squared_integrable G c i hBU u v U V).mono_set hsub
  have hWi := (weighted_energy_integrable G c i hBU u v U V d hpositiveV hr j k).mono_set hsub
  have hp := (ae_restrict_of_ae_restrict_of_subset hsub
    (reaction_young G c i hBU u v U V d hpositiveU hpositiveV hr hε j k)).mono (fun _ hx => by
      simpa only [mul_assoc] using hx)
  have he := integral_mono_ae hRi ((hGi.const_mul ε).add
    (hWi.const_mul ((17*(SmoothBallSobolev.smoothConstant : ℝ))^2/ε))) hp
  simpa only [Pi.add_apply,integral_add (hGi.const_mul ε)
    (hWi.const_mul ((17*(SmoothBallSobolev.smoothConstant : ℝ))^2/ε)),integral_const_mul] using he

end
end YangMillsUniqueness.Geometry.GeometricCurvatureGeneratorResidual
