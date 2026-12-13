import YangMillsUniqueness.Spatial.LieNeumannSpaces

/-!
# The actual analytic Coulomb map on complete Lie-valued Neumann spaces

The genuine constraint takes values in the closed Lie-valued compatible
L3 target. A constructed bounded projection proves its analytic and
strict differential structure. After embedding, uniqueness of genuine
derivatives identifies the same differential with the actual ambient
Laplacian-plus-bracket operator. No Lie membership of Hessians is assumed.
-/

namespace YangMillsUniqueness.Spatial.LieNeumannCoulombMap
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator LieNeumannSpaces
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)

instance lieX_normedSpace : NormedSpace ℝ (LieX G hr) := Submodule.normedSpace (lieDomain G hr)

def constraint (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : LieX G hr) : LieY G r :=
  ⟨NonlinearCoulombNeumann.constraint hr a ha u.val,
    (mem_lieForcing_iff G _).mpr
      (NonlinearCoulombLie.constraint_mem hr G a ha haLie u.val (value_mem G hr u))⟩

theorem constraint_value (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : LieX G hr) :
    (constraint G hr a ha haLie u).val = NonlinearCoulombNeumann.constraint hr a ha u.val := rfl

theorem constraint_eq_project (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : LieX G hr) :
    constraint G hr a ha haLie u = sourceProjection G (NonlinearCoulombNeumann.constraint hr a ha u.val) := by
  apply Subtype.ext
  exact (sourceProjection_eq_self G _ (constraint G hr a ha haLie u).property).symm

theorem analytic (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : LieX G hr) : AnalyticAt ℝ (constraint G hr a ha haLie) u := by
  have hc := (NonlinearCoulombNeumann.analytic hr a ha u.val).comp
    ((lieDomain G hr).subtypeL.analyticAt u)
  have hp := ((sourceProjection (r := r) G).analyticAt
    (NonlinearCoulombNeumann.constraint hr a ha u.val)).comp
      (f := fun v : LieX G hr => NonlinearCoulombNeumann.constraint hr a ha v.val) hc
  convert hp using 1
  funext v
  exact constraint_eq_project G hr a ha haLie v

def linearization (a : NonlinearCoulombData.Coefficient rank 0 r) : LieX G hr →L[ℝ] LieY G r :=
  (sourceProjection G).comp ((NonlinearCoulombNeumann.linearization hr a).comp (lieDomain G hr).subtypeL)

theorem strict_derivative_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie) :
    HasStrictFDerivAt (constraint G hr a ha haLie) (linearization G hr a) 0 := by
  have hc := (NonlinearCoulombNeumann.strict_derivative_zero hr a ha).comp
    (0 : LieX G hr) ((lieDomain G hr).subtypeL.hasStrictFDerivAt)
  have hp := ((sourceProjection (r := r) G).hasStrictFDerivAt).comp (0 : LieX G hr) hc
  convert hp using 1
  · funext u
    exact constraint_eq_project G hr a ha haLie u
  · rfl

/-- Embedding the Lie differential gives the genuine ambient differential by uniqueness. -/
theorem linearization_value (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie) :
    (lieForcing (r := r) G).subtypeL.comp (linearization G hr a) =
      (NonlinearCoulombNeumann.linearization hr a).comp (lieDomain G hr).subtypeL := by
  have h := (lieForcing (r := r) G).subtypeL.hasFDerivAt.comp (0 : LieX G hr)
    (strict_derivative_zero G hr a ha haLie).hasFDerivAt
  have hc := (NonlinearCoulombNeumann.strict_derivative_zero hr a ha).hasFDerivAt.comp
    (0 : LieX G hr) ((lieDomain G hr).subtypeL.hasFDerivAt)
  exact h.unique hc

theorem linearization_ae (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : LieX G hr) :
    (linearization G hr a u).val.val =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => ∑ i : Fin 4,
      (ThirdSobolevGraph.hessian (ball (0 : Domain) r) u.val.val x i i +
        ⁅a x i,ThirdSobolevGraph.gradient (ball (0 : Domain) r) u.val.val x i⁆) := by
  have hv := congrArg (fun L : LieX G hr →L[ℝ] Forcing rank r => L u)
    (linearization_value G hr a ha haLie)
  change (linearization G hr a u).val = NonlinearCoulombNeumann.linearization hr a u.val at hv
  rw [congrArg Subtype.val hv]
  exact NonlinearCoulombNeumann.linearization_ae hr a ha u.val

/-- The projected Lie derivative is literally Delta plus the actual bracket drift after inclusion. -/
theorem linearization_ambient (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie) :
    (compatibleForcing (rank := rank) (r := r)).subtypeL.comp
      ((lieForcing (r := r) G).subtypeL.comp (linearization G hr a)) =
      (NonlinearCoulombDerivative.laplacian 0 + ThirdSobolevDrift.drift 0 hr a).comp
        ((neumannDomain (rank := rank) hr).subtypeL.comp (lieDomain G hr).subtypeL) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [linearization_ae G hr a ha haLie u,
    NonlinearCoulombDerivative.laplacian_ae 0 u.val.val,
    ThirdSobolevDrift.drift_ae 0 hr a u.val.val,
    Lp.coeFn_add (NonlinearCoulombDerivative.laplacian 0 u.val.val)
      (ThirdSobolevDrift.drift 0 hr a u.val.val)] with x hl hΔ hd hs
  change (linearization G hr a u).val.val x =
    (NonlinearCoulombDerivative.laplacian 0 u.val.val + ThirdSobolevDrift.drift 0 hr a u.val.val) x
  rw [hl,hs]
  change _ = NonlinearCoulombDerivative.laplacian 0 u.val.val x + ThirdSobolevDrift.drift 0 hr a u.val.val x
  exact (Finset.sum_add_distrib).trans (congrArg₂ (fun X Y : MatrixFiber rank => X+Y) hΔ.symm hd.symm)

@[simp] theorem constraint_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie) :
    constraint G hr a ha haLie 0 = 0 := by
  apply Subtype.ext
  exact NonlinearCoulombNeumann.constraint_zero hr a ha

end
end YangMillsUniqueness.Spatial.LieNeumannCoulombMap
