import YangMillsUniqueness.Spatial.PreparedPhysicalCoulombBranch
import YangMillsUniqueness.Spatial.CoulombFluxFour

/-!
# Actual L4 flux margin along the constructed prepared Coulomb branch

This is continuity of the literal transformed coefficient along the
already constructed gauge parameter, on its actual open parameter
neighborhood. It does not assume or assert continuity of a family of
target nodes.
-/

namespace YangMillsUniqueness.Spatial.PreparedCoulombFluxMargin
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment LieNeumannSpaces
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (G : ClosedMatrixGroup rank) (hr : 0 < r)
variable (a : NonlinearCoulombData.Coefficient rank 0 r)
variable (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
variable (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
variable (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
variable (hs2 : BallCriticalNeumannInverse.size rank a < 1)
variable (S : BoundedGaugeConjugationData.Field rank r)
variable (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier)
variable (A : X → MatrixConnection rank)
variable (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × EuclideanFour => A z.1 z.2 i))
variable (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ : X)

def jointData (t : X) : LieParametricCoulombMap.Joint G hr :=
  (BoundedGaugeConjugationLie.conjugation G hr S hS
      (PreparedNeumannPath.variation G hr A hA hLie t₀ t),
    PreparedPhysicalCoulombBranch.solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t)

def flux (t : X) : CoulombFluxFour.Coefficient rank r :=
  CoulombFluxFour.jointFlux hr a
    (LieParametricCoulombMap.ambientJoint G hr
      (jointData G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t))

theorem flux_eq (t : X) : flux G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t =
    CoulombFluxFour.gaugeFlux hr
      (a + NeumannPerturbationGraph.lieCoefficient G hr
        (BoundedGaugeConjugationLie.conjugation G hr S hS
          (PreparedNeumannPath.variation G hr A hA hLie t₀ t)))
      (PreparedPhysicalCoulombBranch.solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t).val.val := rfl

theorem jointData_continuousOn :
    ContinuousOn (jointData G hr a ha haLie hs3 hs2 S hS A hA hLie t₀)
      (PreparedPhysicalCoulombBranch.parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀) := by
  have hp : Continuous (fun t : X => BoundedGaugeConjugationLie.conjugation G hr S hS
      (PreparedNeumannPath.variation G hr A hA hLie t₀ t)) :=
    (BoundedGaugeConjugationLie.conjugation G hr S hS).continuous.comp
      (PreparedNeumannPath.continuous_variation G hr A hA hLie t₀)
  exact hp.continuousOn.prodMk
    (PreparedPhysicalCoulombBranch.solution_continuousOn G hr a ha haLie hs3 hs2 S hS A hA hLie t₀)

theorem flux_continuousOn :
    ContinuousOn (flux G hr a ha haLie hs3 hs2 S hS A hA hLie t₀)
      (PreparedPhysicalCoulombBranch.parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀) := by
  have hq := (LieParametricCoulombMap.ambientJoint G hr).continuous.comp_continuousOn
    (jointData_continuousOn G hr a ha haLie hs3 hs2 S hS A hA hLie t₀)
  exact (CoulombFluxFour.jointFlux_continuous hr a).comp_continuousOn hq

theorem jointData_base : jointData G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t₀ = 0 := by
  apply Prod.ext
  · exact (congrArg (BoundedGaugeConjugationLie.conjugation G hr S hS)
      (PreparedNeumannPath.variation_self G hr A hA hLie t₀)).trans
        (BoundedGaugeConjugationLie.conjugation G hr S hS).map_zero
  · exact PreparedPhysicalCoulombBranch.solution_base G hr a ha haLie hs3 hs2 S hS A hA hLie t₀

theorem flux_base : flux G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t₀ = a := by
  have hq := (congrArg (LieParametricCoulombMap.ambientJoint G hr)
    (jointData_base G hr a ha haLie hs3 hs2 S hS A hA hLie t₀)).trans
      (LieParametricCoulombMap.ambientJoint G hr).map_zero
  exact (congrArg (CoulombFluxFour.jointFlux hr a) hq).trans (CoulombFluxFour.jointFlux_zero hr a)

theorem flux_continuousAt_base :
    ContinuousAt (flux G hr a ha haLie hs3 hs2 S hS A hA hLie t₀) t₀ :=
  (flux_continuousOn G hr a ha haLie hs3 hs2 S hS A hA hLie t₀).continuousAt
    ((PreparedPhysicalCoulombBranch.parameterSet_open G hr a ha haLie hs3 hs2 S hS A hA hLie t₀).mem_nhds
      (PreparedPhysicalCoulombBranch.base_parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀))

/-- A strict bound for the actual base coefficient persists along the
actual prepared branch near the base parameter. -/
theorem eventually_norm_lt {ρ : ℝ} (hρ : ‖a‖ < ρ) :
    ∀ᶠ t in 𝓝 t₀, ‖flux G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t‖ < ρ := by
  have hb : ‖flux G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t₀‖ < ρ := by
    rw [flux_base]
    exact hρ
  exact (flux_continuousAt_base G hr a ha haLie hs3 hs2 S hS A hA hLie t₀).norm.eventually
    (isOpen_Iio.mem_nhds hb)

end
end YangMillsUniqueness.Spatial.PreparedCoulombFluxMargin
