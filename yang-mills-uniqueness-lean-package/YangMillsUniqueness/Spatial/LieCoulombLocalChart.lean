import YangMillsUniqueness.Spatial.LieNeumannCoulombMap
import YangMillsUniqueness.Spatial.ThirdNeumannCriticalInverseThree
import YangMillsUniqueness.Spatial.ThirdNeumannLiePreservation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Actual fixed-connection Lie Coulomb local chart

The constructed critical matrix inverse and proved Lie preservation
give an actual continuous linear equivalence for the Lie differential.
The genuine inverse function theorem then constructs open neighborhoods
and a unique local solution of the actual compatible Lie divergence
equation. The connection is fixed and already weak normal Coulomb;
parameterized openness as the physical connection varies is separate.
-/

namespace YangMillsUniqueness.Spatial.LieCoulombLocalChart
noncomputable section
open MeasureTheory Geometry Set Metric Filter Function
open WeakCoulombAlignment ThirdNeumannOperator LieNeumannSpaces
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)

theorem linearization_apply_value (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : LieX G hr) :
    (LieNeumannCoulombMap.linearization G hr a u).val = NonlinearCoulombNeumann.linearization hr a u.val :=
  congrArg (fun L : LieX G hr →L[ℝ] Forcing rank r => L u)
    (LieNeumannCoulombMap.linearization_value G hr a ha haLie)

theorem linearization_injective (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1) :
    Injective (LieNeumannCoulombMap.linearization G hr a) := by
  intro u v huv
  apply Subtype.ext
  apply (ThirdNeumannCriticalInverseThree.nonlinearEquivalence hr a ha hs3).injective
  calc
    _ = NonlinearCoulombNeumann.linearization hr a u.val :=
      ThirdNeumannCriticalInverseThree.nonlinearEquivalence_apply hr a ha hs3 u.val
    _ = (LieNeumannCoulombMap.linearization G hr a u).val :=
      (linearization_apply_value G hr a ha haLie u).symm
    _ = (LieNeumannCoulombMap.linearization G hr a v).val := congrArg Subtype.val huv
    _ = NonlinearCoulombNeumann.linearization hr a v.val := linearization_apply_value G hr a ha haLie v
    _ = _ := (ThirdNeumannCriticalInverseThree.nonlinearEquivalence_apply hr a ha hs3 v.val).symm

theorem linearization_surjective (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) :
    Surjective (LieNeumannCoulombMap.linearization G hr a) := by
  intro f
  let E := ThirdNeumannCriticalInverseThree.nonlinearEquivalence hr a ha hs3
  let z := E.symm f.val
  have hz : NonlinearCoulombNeumann.linearization hr a z = f.val := by
    rw [← ThirdNeumannCriticalInverseThree.nonlinearEquivalence_apply hr a ha hs3]
    exact E.apply_symm_apply f.val
  have hzPos : ThirdNeumannCompatibleDrift.equation hr a ha z = -f.val := by
    have he := congrArg (fun L : Space rank hr →L[ℝ] Forcing rank r => L z)
      (ThirdNeumannCompatibleDrift.nonlinear_linearization_eq_neg_equation hr a ha)
    change NonlinearCoulombNeumann.linearization hr a z = -(ThirdNeumannCompatibleDrift.equation hr a ha z) at he
    calc
      _ = -NonlinearCoulombNeumann.linearization hr a z := by rw [he,neg_neg]
      _ = _ := congrArg Neg.neg hz
  have hfLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), (-f.val).val x ∈ G.lie := by
    filter_upwards [source_mem G f,Lp.coeFn_neg f.val.val] with x hx hn
    change (-f.val.val) x ∈ G.lie
    rw [hn]
    exact G.lie.neg_mem hx
  have hLie := (ThirdNeumannLiePreservation.solution_mem hr G a ha hs2 haLie (-f.val) hfLie z hzPos).1
  let u : LieX G hr := ⟨z,(mem_lieDomain_iff G hr z).mpr hLie⟩
  refine ⟨u,?_⟩
  apply Subtype.ext
  exact (linearization_apply_value G hr a ha haLie u).trans hz

def derivativeEquivalence (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) : LieX G hr ≃L[ℝ] LieY G r :=
  ContinuousLinearEquiv.ofBijective (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ)
    (E := LieX G hr) (F := LieY G r) (LieNeumannCoulombMap.linearization G hr a)
    (LinearMap.ker_eq_bot.mpr (linearization_injective G hr a ha haLie hs3))
    (LinearMap.range_eq_top.mpr (linearization_surjective G hr a ha haLie hs3 hs2))

theorem derivativeEquivalence_coe (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) :
    (derivativeEquivalence G hr a ha haLie hs3 hs2 : LieX G hr →L[ℝ] LieY G r) =
      LieNeumannCoulombMap.linearization G hr a := by
  unfold derivativeEquivalence
  exact ContinuousLinearEquiv.coe_ofBijective _ _ _

theorem strict_derivative_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) :
    HasStrictFDerivAt (LieNeumannCoulombMap.constraint G hr a ha haLie)
      (derivativeEquivalence G hr a ha haLie hs3 hs2 : LieX G hr →L[ℝ] LieY G r) 0 := by
  rw [derivativeEquivalence_coe]
  exact LieNeumannCoulombMap.strict_derivative_zero G hr a ha haLie

def chart (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) : OpenPartialHomeomorph (LieX G hr) (LieY G r) :=
  (strict_derivative_zero G hr a ha haLie hs3 hs2).toOpenPartialHomeomorph
    (LieNeumannCoulombMap.constraint G hr a ha haLie)

theorem chart_apply (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) (u : LieX G hr) :
    chart G hr a ha haLie hs3 hs2 u = LieNeumannCoulombMap.constraint G hr a ha haLie u := rfl

theorem zero_source (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) :
    (0 : LieX G hr) ∈ (chart G hr a ha haLie hs3 hs2).source :=
  (strict_derivative_zero G hr a ha haLie hs3 hs2).mem_toOpenPartialHomeomorph_source

theorem zero_target (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) :
    (0 : LieY G r) ∈ (chart G hr a ha haLie hs3 hs2).target := by
  have h := (chart G hr a ha haLie hs3 hs2).map_source (zero_source G hr a ha haLie hs3 hs2)
  rw [chart_apply,LieNeumannCoulombMap.constraint_zero] at h
  exact h

theorem unique_solution (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) (f : LieY G r)
    (hf : f ∈ (chart G hr a ha haLie hs3 hs2).target) :
    ∃! u : LieX G hr, u ∈ (chart G hr a ha haLie hs3 hs2).source ∧
      LieNeumannCoulombMap.constraint G hr a ha haLie u = f := by
  let e := chart G hr a ha haLie hs3 hs2
  refine ⟨e.symm f,⟨e.map_target hf,?_⟩,?_⟩
  · exact (chart_apply G hr a ha haLie hs3 hs2 (e.symm f)).symm.trans (e.right_inv hf)
  intro u hu
  have he := e.left_inv hu.1
  exact he.symm.trans (congrArg (fun y => e.symm y)
    ((chart_apply G hr a ha haLie hs3 hs2 u).trans hu.2))

theorem exists_neighborhoods (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) :
    ∃ U : Set (LieX G hr), ∃ V : Set (LieY G r), IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧
      ∀ f ∈ V, ∃! u : LieX G hr, u ∈ U ∧ LieNeumannCoulombMap.constraint G hr a ha haLie u=f :=
  ⟨(chart G hr a ha haLie hs3 hs2).source,(chart G hr a ha haLie hs3 hs2).target,
    (chart G hr a ha haLie hs3 hs2).open_source,(chart G hr a ha haLie hs3 hs2).open_target,
    zero_source G hr a ha haLie hs3 hs2,zero_target G hr a ha haLie hs3 hs2,
    unique_solution G hr a ha haLie hs3 hs2⟩

theorem local_inverse_continuousAt_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
    (hs2 : BallCriticalNeumannInverse.size rank a < 1) :
    ContinuousAt (chart G hr a ha haLie hs3 hs2).symm (0 : LieY G r) :=
  (chart G hr a ha haLie hs3 hs2).continuousAt_symm (zero_target G hr a ha haLie hs3 hs2)

end
end YangMillsUniqueness.Spatial.LieCoulombLocalChart
