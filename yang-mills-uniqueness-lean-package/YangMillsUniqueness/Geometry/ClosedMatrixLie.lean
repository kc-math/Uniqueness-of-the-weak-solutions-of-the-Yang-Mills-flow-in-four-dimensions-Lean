import YangMillsUniqueness.Geometry.ClosedMatrixGroup
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The actual Lie algebra of a closed orthogonal matrix group

One-parameter generators define a real submodule. A derivative of an
actual group-valued curve through identity generates a one-parameter
subgroup: compare its small increments with the matrix exponential,
use the orthogonal power-difference bound, and pass through closedness.
No tangent-membership or Lie-algebra-existence contract is assumed.

Adapted from YM/Gauge/Lie.lean in OpenAI-YM-20261028, revision
3456e5e75cf8d4cd558955a5c7638fba2d68f464, Apache-2.0.
Changes: real MatrixFiber, closed orthogonal sets, explicit real exponential,
Lean 4.24.0 APIs and the existing Frobenius isometries. See OPENAI_YM_REUSE.md
and third_party_licenses/OpenAI-YM-Apache-2.0.txt.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup

noncomputable section
open Filter Set NormedSpace
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

def Generates (X : MatrixFiber rank) : Prop := ∀ t : ℝ, exp (t • X) ∈ G.carrier

section Curve
variable {f : ℝ → MatrixFiber rank} {X : MatrixFiber rank}

theorem tangent_skew (h : HasDerivAt f X 0) (h0 : f 0 = 1) (hm : ∀ t, f t ∈ G.carrier) :
    MatrixFiber.transpose X = -X := by
  have hg : f*(fun t => MatrixFiber.transpose (f t)) = fun _ => 1 := by
    funext t
    exact G.orthogonal _ (hm t)
  have ht : HasDerivAt (fun t => MatrixFiber.transpose (f t)) (MatrixFiber.transpose X) 0 :=
    MatrixFiber.transposeL.hasFDerivAt.comp_hasDerivAt 0 h
  have hp := h.mul ht
  rw [hg, h0] at hp
  have he := hp.unique (hasDerivAt_const (0 : ℝ) (1 : MatrixFiber rank))
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [MatrixFiber.transpose_one, one_mul, mul_one, add_comm] using he

theorem generates_skew (h : G.Generates X) : MatrixFiber.transpose X = -X := by
  apply G.tangent_skew (f := fun t : ℝ => exp (t • X)) _ (by simp) h
  simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const X (0 : ℝ)

theorem tangent_approx (h : HasDerivAt f X 0) (h0 : f 0 = 1) (hm : ∀ t, f t ∈ G.carrier) :
    Tendsto (fun n : ℕ => (f (n : ℝ)⁻¹)^n) atTop (𝓝 (exp X)) := by
  let F (t : ℝ) : MatrixFiber rank := exp (t • X)
  have he : HasDerivAt F X 0 := by
    simpa only [F, zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hk : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [mem_compl_iff, mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero] using hn.ne'
  have e : F 0 = 1 := by simp only [F, zero_smul, exp_zero]
  have hd : Tendsto (fun n : ℕ => (n : ℝ)*‖f (n : ℝ)⁻¹-F (n : ℝ)⁻¹‖) atTop (𝓝 0) := by
    have hlim := ((hasDerivAt_iff_tendsto_slope.mp (h.sub he)).norm).comp hk
    simpa only [Function.comp_def, slope_def_module, sub_zero, inv_inv, Pi.sub_apply,
      e, h0, sub_self, norm_smul, Real.norm_natCast, norm_zero] using hlim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hd
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hX := G.tangent_skew h h0 hm
  have hpow : F (n : ℝ)⁻¹^n = exp X := by
    dsimp only [F]
    letI := NormedAlgebra.restrictScalars ℚ ℝ (MatrixFiber rank)
    have e0 : exp (n • ((n : ℝ)⁻¹ • X)) = exp ((n : ℝ)⁻¹ • X)^n := exp_nsmul n _
    rw [← e0, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀, one_smul]
    exact ne_of_gt (by exact_mod_cast hn)
  rw [← hpow]
  apply orthogonal_pow_difference
  · exact G.orthogonal _ (hm _)
  · exact OrthogonalTarget.exp_smul_mem_of_skew hX _

theorem tangent_generates (h : HasDerivAt f X 0) (h0 : f 0 = 1) (hm : ∀ t, f t ∈ G.carrier) :
    G.Generates X := by
  intro t
  let F := fun s : ℝ => f (t*s)
  have dh : HasDerivAt F (t • X) 0 := by
    simpa only [F, Function.comp_def, mul_one] using h.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_mul t) (by simp)
  apply G.closed.mem_of_tendsto (G.tangent_approx dh (by simp only [F, mul_zero, h0]) (fun s => hm (t*s)))
  exact Eventually.of_forall (fun n => G.pow_mem (hm (t*(n : ℝ)⁻¹)) n)

end Curve

theorem generates_add {X Y : MatrixFiber rank} (hx : G.Generates X) (hy : G.Generates Y) :
    G.Generates (X+Y) := by
  let f := fun t : ℝ => exp (t • X)
  let g := fun t : ℝ => exp (t • Y)
  apply G.tangent_generates (f := f*g) _ (by simp [f, g])
  · intro t
    exact G.mul_mem (hx t) (hy t)
  have h := (hasDerivAt_exp_smul_const X (0 : ℝ)).mul (hasDerivAt_exp_smul_const Y (0 : ℝ))
  simpa only [f, g, zero_smul, exp_zero, one_mul, mul_one] using h

def lie : Submodule ℝ (MatrixFiber rank) where
  carrier := G.Generates
  add_mem' := G.generates_add
  zero_mem' := by intro t; simpa only [smul_zero, exp_zero] using G.one_mem
  smul_mem' s X h t := by rw [smul_smul]; exact h (t*s)

@[simp] theorem mem_lie (X : MatrixFiber rank) : X ∈ G.lie ↔ G.Generates X := Iff.rfl

theorem closed_lie : IsClosed (G.lie : Set (MatrixFiber rank)) := G.lie.closed_of_finiteDimensional

theorem lie_skew {X : MatrixFiber rank} (hX : X ∈ G.lie) : MatrixFiber.transpose X = -X :=
  G.generates_skew hX


def conjugate (Q X : MatrixFiber rank) : MatrixFiber rank := Q*X*MatrixFiber.transpose Q

theorem exp_conjugate {Q : MatrixFiber rank} (hQ : Q ∈ G.carrier) (X : MatrixFiber rank) :
    exp (conjugate Q X) = conjugate Q (exp X) := by
  let w : (MatrixFiber rank)ˣ := ⟨Q, MatrixFiber.transpose Q, G.orthogonal Q hQ, G.left_inverse hQ⟩
  letI := NormedAlgebra.restrictScalars ℚ ℝ (MatrixFiber rank)
  exact exp_units_conj w X

theorem conjugate_mem {Q X : MatrixFiber rank} (hQ : Q ∈ G.carrier) (hX : X ∈ G.lie) :
    conjugate Q X ∈ G.lie := by
  intro t
  have he : t • conjugate Q X = conjugate Q (t • X) := by
    simp only [conjugate, mul_smul_comm, smul_mul_assoc]
  rw [he, G.exp_conjugate hQ]
  exact G.mul_mem (G.mul_mem hQ (hX t)) (G.transpose_mem hQ)

/-- The one-parameter subspace is closed under the actual matrix bracket. -/
theorem bracket_mem {X Y : MatrixFiber rank} (hX : X ∈ G.lie) (hY : Y ∈ G.lie) :
    ⁅X,Y⁆ ∈ G.lie := by
  let a := fun t : ℝ => exp (t • X)
  let f := fun t : ℝ => a t*Y*MatrixFiber.transpose (a t)
  have hall (t : ℝ) : f t ∈ G.lie := G.conjugate_mem (hX t) hY
  have he : HasDerivAt a X 0 := by
    simpa only [a, zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const X (0 : ℝ)
  have ht : HasDerivAt (fun t => MatrixFiber.transpose (a t)) (MatrixFiber.transpose X) 0 :=
    MatrixFiber.transposeL.hasFDerivAt.comp_hasDerivAt 0 he
  have H : HasDerivAt f (X*Y-Y*X) 0 := by
    have hd := (he.mul_const Y).mul ht
    have ha : a 0 = 1 := by simp only [a, zero_smul, exp_zero]
    simpa only [f, ha, one_mul, MatrixFiber.transpose_one, G.lie_skew hX, mul_one,
      mul_neg, sub_eq_add_neg, Pi.mul_def] using hd
  apply G.closed_lie.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp H)
  filter_upwards with t
  rw [slope_def_module]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hall _) (hall _))

/-- Only local group membership is needed at a differentiability point. -/
theorem tangent_mem_lie_eventually {f : ℝ → MatrixFiber rank} {X : MatrixFiber rank}
    (h : HasDerivAt f X 0) (h0 : f 0 = 1) (hm : ∀ᶠ t in 𝓝 0, f t ∈ G.carrier) :
    X ∈ G.lie := by
  classical
  let g (t : ℝ) := if f t ∈ G.carrier then f t else 1
  have heq : g =ᶠ[𝓝 0] f := hm.mono (fun t ht => ite_eq_left ht)
  have hg0 : g 0 = 1 := by simp only [g, h0, ite_eq_left G.one_mem]
  apply G.tangent_generates (h.congr_of_eventuallyEq heq) hg0
  intro t
  dsimp only [g]
  split_ifs with ht
  · exact ht
  · exact G.one_mem

/-- The actual logarithmic derivative of a locally group-valued
 differentiable curve lies in the constructed Lie algebra. -/
theorem logarithmicDerivative_mem_lie {f : ℝ → MatrixFiber rank} {X : MatrixFiber rank} {t : ℝ}
    (h : HasDerivAt f X t) (hm : ∀ᶠ s in 𝓝 t, f s ∈ G.carrier) :
    MatrixFiber.transpose (f t)*X ∈ G.lie := by
  have hQ : f t ∈ G.carrier :=
    show t ∈ {s : ℝ | f s ∈ G.carrier} from mem_of_mem_nhds hm
  let g := fun s : ℝ => MatrixFiber.transpose (f t)*f (t+s)
  have hf : HasDerivAt (fun s => f (t+s)) X 0 := by
    simpa only [Function.comp_def, one_smul] using
      h.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add t) (by simp)
  have hg : HasDerivAt g (MatrixFiber.transpose (f t)*X) 0 :=
    (ContinuousLinearMap.mul ℝ (MatrixFiber rank) (MatrixFiber.transpose (f t))).hasFDerivAt.comp_hasDerivAt 0 hf
  have hg0 : g 0 = 1 := by
    change MatrixFiber.transpose (f t)*f (t+0) = 1
    rw [add_zero]
    exact G.left_inverse hQ
  have ht : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by
    have hc : Continuous (fun s : ℝ => t+s) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0 : ℝ)
  apply G.tangent_mem_lie_eventually hg hg0
  filter_upwards [ht.eventually hm] with s hs
  exact G.mul_mem (G.transpose_mem hQ) hs


/-- Compatibility with the previously constructed full orthogonal target. -/
theorem fullOrthogonal_lie_eq_skewSpace : (fullOrthogonal rank).lie = OrthogonalTarget.skewSpace rank := by
  apply Submodule.ext
  intro X
  constructor
  · intro hX
    exact (OrthogonalTarget.mem_skewSpace_iff X).mpr ((fullOrthogonal rank).lie_skew hX)
  · intro hX t
    exact OrthogonalTarget.exp_smul_mem hX t

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
