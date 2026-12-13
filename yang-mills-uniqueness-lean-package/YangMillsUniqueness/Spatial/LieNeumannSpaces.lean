import YangMillsUniqueness.Spatial.NonlinearCoulombLie

/-!
# Actual complete Lie-valued Neumann spaces

Pointwise orthogonal projection onto the actual matrix Lie algebra is a
bounded map on L3. It commutes with the actual matrix integral, hence
preserves compatible forcing. Projection defects define closed linear
subspaces on the genuine Neumann W2,3 domain and compatible L3 target.
-/

namespace YangMillsUniqueness.Spatial.LieNeumannSpaces
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

def pointwiseProjection (G : ClosedMatrixGroup rank) : ForcingValue rank r →L[ℝ] ForcingValue rank r :=
  G.lie.starProjection.compLpL 3 (domainMeasure (ball (0 : Domain) r))

theorem pointwiseProjection_ae (G : ClosedMatrixGroup rank) (f : ForcingValue rank r) :
    pointwiseProjection G f =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => G.lie.starProjection (f x) :=
  G.lie.starProjection.coeFn_compLpL f

theorem pointwiseProjection_eq_self_iff (G : ClosedMatrixGroup rank) (f : ForcingValue rank r) :
    pointwiseProjection G f = f ↔ ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f x ∈ G.lie := by
  constructor
  · intro he
    filter_upwards [pointwiseProjection_ae G f] with x hx
    rw [he] at hx
    exact G.lie.starProjection_eq_self_iff.mp hx.symm
  · intro hf
    apply Lp.ext
    filter_upwards [pointwiseProjection_ae G f,hf] with x hx hmem
    exact hx.trans (G.lie.starProjection_eq_self_iff.mpr hmem)

theorem integral_projection (G : ClosedMatrixGroup rank) (f : ForcingValue rank r) :
    integralL (pointwiseProjection G f) = G.lie.starProjection (integralL f) := by
  rw [integralL_apply,integralL_apply]
  calc
    _ = ∫ x, G.lie.starProjection (f x) ∂domainMeasure (ball (0 : Domain) r) :=
      integral_congr_ae (pointwiseProjection_ae G f)
    _ = _ := G.lie.starProjection.integral_comp_comm ((Lp.memLp f).integrable (by norm_num))

def compatibleProjection (G : ClosedMatrixGroup rank) : Forcing rank r →L[ℝ] Forcing rank r :=
  ((pointwiseProjection G).comp (compatibleForcing (rank := rank) (r := r)).subtypeL).codRestrict
    compatibleForcing (fun f => by
      change integralL (pointwiseProjection G f.val) = 0
      have hf : integralL f.val = 0 := f.property
      rw [integral_projection,hf,map_zero])

@[simp] theorem compatibleProjection_val (G : ClosedMatrixGroup rank) (f : Forcing rank r) :
    (compatibleProjection G f).val = pointwiseProjection G f.val := rfl

def lieForcing (G : ClosedMatrixGroup rank) : Submodule ℝ (Forcing rank r) :=
  LinearMap.ker (compatibleProjection G - ContinuousLinearMap.id ℝ (Forcing rank r)).toLinearMap

theorem lieForcing_isClosed (G : ClosedMatrixGroup rank) :
    IsClosed (lieForcing (r := r) G : Set (Forcing rank r)) := by
  unfold lieForcing
  exact ContinuousLinearMap.isClosed_ker (compatibleProjection G - ContinuousLinearMap.id ℝ (Forcing rank r))

abbrev LieY (G : ClosedMatrixGroup rank) (r : ℝ) := lieForcing (r := r) G

instance lieY_completeSpace (G : ClosedMatrixGroup rank) : CompleteSpace (LieY G r) :=
  (lieForcing_isClosed (r := r) G).completeSpace_coe

theorem mem_lieForcing_iff (G : ClosedMatrixGroup rank) (f : Forcing rank r) :
    f ∈ lieForcing G ↔ ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f.val x ∈ G.lie := by
  change compatibleProjection G f - f = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro he
    apply (pointwiseProjection_eq_self_iff G f.val).mp
    exact congrArg Subtype.val he
  · intro hf
    apply Subtype.ext
    exact (pointwiseProjection_eq_self_iff G f.val).mpr hf

def sourceProjection (G : ClosedMatrixGroup rank) : Forcing rank r →L[ℝ] LieY G r :=
  (compatibleProjection G).codRestrict (lieForcing G) (fun f => by
    apply (mem_lieForcing_iff G _).mpr
    filter_upwards [pointwiseProjection_ae G f.val] with x hx
    change (pointwiseProjection G f.val) x ∈ G.lie
    rw [hx]
    exact G.lie.starProjection_apply_mem _)

theorem sourceProjection_eq_self (G : ClosedMatrixGroup rank) (f : Forcing rank r)
    (hf : f ∈ lieForcing G) : (sourceProjection G f).val = f := by
  change compatibleProjection G f = f
  exact sub_eq_zero.mp hf

def neumannValue (hr : 0 < r) : Space rank hr →L[ℝ] ForcingValue rank r :=
  (ThirdSobolevGraph.value (ball (0 : Domain) r)).comp (neumannDomain (rank := rank) hr).subtypeL

def lieDomain (G : ClosedMatrixGroup rank) (hr : 0 < r) : Submodule ℝ (Space rank hr) :=
  LinearMap.ker ((pointwiseProjection G - ContinuousLinearMap.id ℝ (ForcingValue rank r)).comp (neumannValue hr)).toLinearMap

theorem lieDomain_isClosed (G : ClosedMatrixGroup rank) (hr : 0 < r) :
    IsClosed (lieDomain G hr : Set (Space rank hr)) := by
  unfold lieDomain
  exact ContinuousLinearMap.isClosed_ker
    ((pointwiseProjection G - ContinuousLinearMap.id ℝ (ForcingValue rank r)).comp (neumannValue hr))

abbrev LieX (G : ClosedMatrixGroup rank) (hr : 0 < r) := lieDomain G hr

instance lieX_completeSpace (G : ClosedMatrixGroup rank) (hr : 0 < r) : CompleteSpace (LieX G hr) :=
  (lieDomain_isClosed G hr).completeSpace_coe

theorem mem_lieDomain_iff (G : ClosedMatrixGroup rank) (hr : 0 < r) (u : Space rank hr) :
    u ∈ lieDomain G hr ↔ ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r),
      ThirdSobolevGraph.value (ball (0 : Domain) r) u.val x ∈ G.lie := by
  change pointwiseProjection G (neumannValue hr u) - neumannValue hr u = 0 ↔ _
  rw [sub_eq_zero]
  exact pointwiseProjection_eq_self_iff G (neumannValue hr u)

theorem value_mem (G : ClosedMatrixGroup rank) (hr : 0 < r) (u : LieX G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r),
      ThirdSobolevGraph.value (ball (0 : Domain) r) u.val.val x ∈ G.lie :=
  (mem_lieDomain_iff G hr u.val).mp u.property

theorem source_mem (G : ClosedMatrixGroup rank) (f : LieY G r) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f.val.val x ∈ G.lie :=
  (mem_lieForcing_iff G f.val).mp f.property

end
end YangMillsUniqueness.Spatial.LieNeumannSpaces
