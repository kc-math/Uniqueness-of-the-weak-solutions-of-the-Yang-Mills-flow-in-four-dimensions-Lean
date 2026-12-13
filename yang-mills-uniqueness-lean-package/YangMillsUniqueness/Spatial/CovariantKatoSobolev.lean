import YangMillsUniqueness.Spatial.GlobalSobolevCritical
import YangMillsUniqueness.Spatial.SkewLieProjection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! The actual scalar Sobolev inequality on R4 controls compact smooth
Hilbert-valued fields by their covariant first derivatives. The proof uses
sqrt(norm(X)^2 + epsilon^2) - epsilon and a genuine Fatou limit. A pointwise
skew-adjoint connection action cancels exactly. No size, smallness,
regularity, or Coulomb condition on that action is used by the estimate.
The matrix specialization uses the actual Frobenius metric and matrix
commutator; no Lie-algebra derivative contract is assumed. -/

namespace YangMillsUniqueness.Spatial.CovariantKatoSobolev
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment
open scoped Topology ENNReal NNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def regularNorm (ε : ℝ) (X : Domain → E) (x : Domain) : ℝ := Real.sqrt (‖X x‖^2+ε^2)-ε

theorem regularNorm_smooth (ε : ℝ) (hε : 0<ε) (X : Domain → E) (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (regularNorm ε X) :=
  (((hX.norm_sq ℝ).add contDiff_const).sqrt (fun x => ne_of_gt (by positivity : 0<‖X x‖^2+ε^2))).sub contDiff_const

omit [InnerProductSpace ℝ E] in
theorem regularNorm_compact (ε : ℝ) (hε : 0<ε) (X : Domain → E) (hX : HasCompactSupport X) :
    HasCompactSupport (regularNorm ε X) := by
  exact hX.comp_left (g := fun v : E => Real.sqrt (‖v‖^2+ε^2)-ε) (by
    simp only [norm_zero,zero_pow (by norm_num : 2≠0),zero_add,Real.sqrt_sq_eq_abs,abs_of_pos hε,sub_self])

theorem regularNorm_derivative (ε : ℝ) (hε : 0<ε) (X : Domain → E) (hX : ContDiff ℝ 1 X)
    (x v : Domain) : fderiv ℝ (regularNorm ε X) x v=
      (Real.sqrt (‖X x‖^2+ε^2))⁻¹*inner ℝ (X x) (fderiv ℝ X x v) := by
  have hp : 0<‖X x‖^2+ε^2 := by positivity
  have hs : Real.sqrt (‖X x‖^2+ε^2)≠0 := (Real.sqrt_pos.mpr hp).ne'
  have hd := ((((hX.differentiable (by simp) x).hasFDerivAt.norm_sq).add_const (ε^2)).sqrt hp.ne').sub_const ε
  rw [show regularNorm ε X=(fun y => Real.sqrt (‖X y‖^2+ε^2)-ε) from rfl,hd.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,smul_eq_mul]
  field_simp [hs]
  ring

def rows (X : Domain → E) (K : Domain → Fin 4 → E →L[ℝ] E) (x : Domain) : PiLp 2 (fun _ : Fin 4 => E) :=
  WithLp.toLp 2 (fun n : Fin 4 => fderiv ℝ X x (EuclideanSpace.basisFun (Fin 4) ℝ n)+K x n (X x))

theorem regularNorm_direction_le (ε : ℝ) (hε : 0<ε) (X : Domain → E) (hX : ContDiff ℝ 1 X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hK : ∀ x n v,inner ℝ v (K x n v)=0)
    (x : Domain) (n : Fin 4) :
    abs (fderiv ℝ (regularNorm ε X) x (EuclideanSpace.basisFun (Fin 4) ℝ n))≤‖rows X K x n‖ := by
  have hs : 0<Real.sqrt (‖X x‖^2+ε^2) := Real.sqrt_pos.mpr (by positivity)
  have hn : ‖X x‖≤Real.sqrt (‖X x‖^2+ε^2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  have hi : inner ℝ (X x) (fderiv ℝ X x (EuclideanSpace.basisFun (Fin 4) ℝ n))=
      inner ℝ (X x) (rows X K x n) := by
    simp only [rows,PiLp.toLp_apply,inner_add_right,hK,add_zero]
  rw [regularNorm_derivative ε hε X hX,hi,abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le)]
  calc
    _ ≤ (Real.sqrt (‖X x‖^2+ε^2))⁻¹*(‖X x‖*‖rows X K x n‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hs.le)
    _ = (‖X x‖/Real.sqrt (‖X x‖^2+ε^2))*‖rows X K x n‖ := by ring
    _ ≤ 1*‖rows X K x n‖ := mul_le_mul_of_nonneg_right ((div_le_one hs).mpr hn) (norm_nonneg _)
    _ = _ := one_mul _

theorem regularNorm_fderiv_le (ε : ℝ) (hε : 0<ε) (X : Domain → E) (hX : ContDiff ℝ 1 X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hK : ∀ x n v,inner ℝ v (K x n v)=0)
    (x : Domain) : ‖fderiv ℝ (regularNorm ε X) x‖≤‖rows X K x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ ≤ ∑ n : Fin 4,‖fderiv ℝ (regularNorm ε X) x (EuclideanSpace.basisFun (Fin 4) ℝ n)‖^2 :=
      BallPoincare.opNorm_sq_le_orthonormal_sum (EuclideanSpace.basisFun (Fin 4) ℝ) _
    _ ≤ ∑ n : Fin 4,‖rows X K x n‖^2 := Finset.sum_le_sum (fun n _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using regularNorm_direction_le ε hε X hX K hK x n) 2)
    _ = _ := (PiLp.norm_sq_eq_of_L2 _ _).symm

def scalarConstant : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Domain) 2

theorem regularNorm_eLpNorm_le (ε : ℝ) (hε : 0 < ε) (X : Domain → E)
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hK : ∀ x n v, inner ℝ v (K x n v) = 0) :
    eLpNorm (regularNorm ε X) 4 volume ≤ scalarConstant * eLpNorm (rows X K) 2 volume := by
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := (volume : Measure Domain))
    (regularNorm_smooth ε hε X hX) (regularNorm_compact ε hε X hc)
    (p := (2 : ℝ≥0)) (p' := (4 : ℝ≥0)) (by norm_num) (by simp [Domain]) (by norm_num [Domain])
  exact hs.trans (mul_le_mul_right (eLpNorm_mono
    ((regularNorm_smooth ε hε X hX).continuous_fderiv (by simp)).aestronglyMeasurable
    (regularNorm_fderiv_le ε hε X hX K hK)) _)

omit [InnerProductSpace ℝ E] in
theorem regularNorm_limit (X : Domain → E) (x : Domain) :
    Tendsto (fun n : ℕ => regularNorm (1 / ((n : ℝ) + 1)) X x) atTop (𝓝 ‖X x‖) := by
  have hn0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using hn0
  have he : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hn
  have hs := (Real.continuous_sqrt.tendsto (‖X x‖ ^ 2 + 0 ^ 2)).comp
    (tendsto_const_nhds.add (he.pow 2))
  simpa only [regularNorm, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    Real.sqrt_sq_eq_abs, abs_norm, sub_zero, Function.comp_def] using hs.sub he

theorem eLpNorm_le_covariant (X : Domain → E) (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) (K : Domain → Fin 4 → E →L[ℝ] E)
    (hK : ∀ x n v, inner ℝ v (K x n v) = 0) :
    eLpNorm X 4 volume ≤ scalarConstant * eLpNorm (rows X K) 2 volume := by
  rw [← eLpNorm_norm X hX.continuous.aestronglyMeasurable]
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (regularNorm_smooth (1 / ((n : ℝ) + 1)) (by positivity) X hX).continuous.aestronglyMeasurable)
    (fun x => ‖X x‖) hX.continuous.norm.aestronglyMeasurable
    (Eventually.of_forall (regularNorm_limit X))).trans
  exact liminf_le_of_frequently_le' (Frequently.of_forall (fun n =>
    regularNorm_eLpNorm_le (1 / ((n : ℝ) + 1)) (by positivity) X hX hc K hK))

theorem rows_continuous (X : Domain → E) (hX : ContDiff ℝ 1 X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hK : ∀ n, Continuous (fun x => K x n)) :
    Continuous (rows X K) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun n =>
    ((hX.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hK n).clm_apply hX.continuous)))

theorem rows_compact (X : Domain → E) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) : HasCompactSupport (rows X K) := by
  apply hc.mono'
  intro x hx
  by_contra hn
  have h0 : X x = 0 := image_eq_zero_of_notMem_tsupport hn
  have hd : fderiv ℝ X x = 0 := fderiv_of_notMem_tsupport ℝ hn
  have hz : rows X K x = 0 := by
    ext n
    simp only [rows, PiLp.toLp_apply, hd, zero_apply,
      h0, map_zero, add_zero, PiLp.zero_apply]
  exact hx hz

theorem rows_memLp (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hK : ∀ n, Continuous (fun x => K x n)) :
    MemLp (rows X K) 2 volume :=
  (rows_continuous X hX K hK).memLp_of_hasCompactSupport (rows_compact X hc K)

theorem norm_class_le_covariant (X : Domain → E) (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) (K : Domain → Fin 4 → E →L[ℝ] E)
    (hK : ∀ x n v, inner ℝ v (K x n v) = 0)
    (Xq : Lp E 4 (volume : Measure Domain))
    (Dq : Lp (PiLp 2 (fun _ : Fin 4 => E)) 2 (volume : Measure Domain))
    (hXq : Xq =ᵐ[volume] X) (hDq : Dq =ᵐ[volume] rows X K) :
    ‖Xq‖ ≤ (scalarConstant : ℝ) * ‖Dq‖ := by
  have h := eLpNorm_le_covariant X hX hc K hK
  rw [← eLpNorm_congr_ae hXq, ← eLpNorm_congr_ae hDq] at h
  have hf : (scalarConstant : ℝ≥0∞) * eLpNorm Dq 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp Dq).eLpNorm_lt_top.ne
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, Lp.norm_def] using
    ENNReal.toReal_mono hf h

section Matrices
variable {rank : ℕ}

theorem inner_commutator_self (a v : MatrixFiber rank) (ha : MatrixFiber.transpose a = -a) :
    inner ℝ v ⁅a, v⁆ = 0 := by
  have h := SkewLieProjection.inner_commutator_skew a v v ha
  have hc : inner ℝ ⁅a, v⁆ v = inner ℝ v ⁅a, v⁆ := real_inner_comm _ _
  linarith

theorem inner_coefficient_commutator_self (a : MatrixFiber rank)
    (ha : MatrixFiber.transpose a = -a) (v : CoefficientFiber rank) :
    inner ℝ v (mapCoefficientsCLM (Reuse.realCommutator a) v) = 0 := by
  simp only [PiLp.inner_apply, mapCoefficientsCLM_apply, mapCoefficients_apply,
    Reuse.realCommutator_apply, inner_commutator_self a _ ha, Finset.sum_const_zero]

def coefficientRows (B : MatrixConnection rank) (X : Domain → CoefficientFiber rank) :=
  rows X (fun x n => mapCoefficientsCLM (Reuse.realCommutator (B x n)))

theorem coefficientRows_apply (B : MatrixConnection rank) (X : Domain → CoefficientFiber rank)
    (hX : ContDiff ℝ 1 X) (x : Domain) (n j : Fin 4) :
    coefficientRows B X x n j =
      fderiv ℝ (fun y => X y j) x (EuclideanSpace.basisFun (Fin 4) ℝ n) + ⁅B x n, X x j⁆ := by
  have hd := ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).hasFDerivAt.comp x
    (hX.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => X y j) x = _ at hd
  rw [hd]
  rfl

theorem eLpNorm_coefficient_le_covariant (B : MatrixConnection rank)
    (hB : ∀ x n, MatrixFiber.transpose (B x n) = -B x n)
    (X : Domain → CoefficientFiber rank) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    eLpNorm X 4 volume ≤ scalarConstant * eLpNorm (coefficientRows B X) 2 volume :=
  eLpNorm_le_covariant X hX hc _ (fun x n v => inner_coefficient_commutator_self _ (hB x n) v)
/-- Only skewness on the support neighborhood is needed. The connection
can be arbitrary outside it: its action on the field vanishes there. -/
theorem eLpNorm_coefficient_le_covariant_on (U : Set Domain) (B : MatrixConnection rank)
    (hB : ∀ x ∈ U, ∀ n, MatrixFiber.transpose (B x n) = -B x n)
    (X : Domain → CoefficientFiber rank) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hU : tsupport X ⊆ U) :
    eLpNorm X 4 volume ≤ scalarConstant * eLpNorm (coefficientRows B X) 2 volume := by
  classical
  let K : Domain → Fin 4 → CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
    fun x n => if x ∈ U then mapCoefficientsCLM (Reuse.realCommutator (B x n)) else 0
  have hK (x : Domain) (n : Fin 4) (v : CoefficientFiber rank) : inner ℝ v (K x n v) = 0 := by
    by_cases hx : x ∈ U
    · simp only [K, ite_eq_left hx]
      exact inner_coefficient_commutator_self _ (hB x hx n) v
    · simp only [K, ite_eq_right hx, zero_apply, inner_zero_right]
  have he : rows X K = coefficientRows B X := by
    funext x
    by_cases hx : x ∈ U
    · simp only [rows, coefficientRows, K, ite_eq_left hx]
    · have hz : X x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hU h))
      simp only [rows, coefficientRows, K, ite_eq_right hx, hz, map_zero]
  simpa only [he] using eLpNorm_le_covariant X hX hc K hK

theorem coefficientRows_zero_off (B : MatrixConnection rank) (X : Domain → CoefficientFiber rank)
    {x : Domain} (hx : x ∉ tsupport X) : coefficientRows B X x = 0 := by
  have hz : X x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hd : fderiv ℝ X x = 0 := fderiv_of_notMem_tsupport ℝ hx
  ext n
  simp only [coefficientRows, rows, PiLp.toLp_apply, hz, hd,
    zero_apply, map_zero, add_zero, PiLp.zero_apply]

/-- Genuine native classes on the working region, with the same compact
field and its actual covariant derivative. No estimate is a hypothesis. -/
theorem norm_local_class_le_covariant (U W : Set Domain) (B : MatrixConnection rank)
    (hB : ∀ x ∈ U, ∀ n, MatrixFiber.transpose (B x n) = -B x n)
    (X : Domain → CoefficientFiber rank) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hU : tsupport X ⊆ U) (hW : tsupport X ⊆ W)
    (Xq : Lp (CoefficientFiber rank) 4 (domainMeasure W))
    (Dq : Lp (PiLp 2 (fun _ : Fin 4 => CoefficientFiber rank)) 2 (domainMeasure W))
    (hXq : Xq =ᵐ[domainMeasure W] X) (hDq : Dq =ᵐ[domainMeasure W] coefficientRows B X) :
    ‖Xq‖ ≤ (scalarConstant : ℝ) * ‖Dq‖ := by
  have hs : Function.support (coefficientRows B X) ⊆ W := by
    intro x hx
    by_contra hn
    exact hx (coefficientRows_zero_off B X (fun h => hn (hW h)))
  have hmK : AEStronglyMeasurable (coefficientRows B X) (volume.restrict (tsupport X)) :=
    ((Lp.aestronglyMeasurable Dq).congr hDq).mono_measure
      (Measure.restrict_mono_set volume hW)
  have hm := (aestronglyMeasurable_indicator_iff (isClosed_tsupport X).measurableSet).mpr hmK
  have heq : (tsupport X).indicator (coefficientRows B X) = coefficientRows B X := by
    funext x
    by_cases hx : x ∈ tsupport X
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,coefficientRows_zero_off B X hx]
  rw [heq] at hm
  have hr := eLpNorm_restrict_eq_of_support_subset (μ := (volume : Measure Domain))
    (p := (2 : ℝ≥0∞)) hm hs
  have h := eLpNorm_coefficient_le_covariant_on U B hB X hX hc hU
  rw [← hr] at h
  have hl : eLpNorm Xq 4 (domainMeasure W) ≤ scalarConstant * eLpNorm Dq 2 (domainMeasure W) := by
    rw [eLpNorm_congr_ae hXq, eLpNorm_congr_ae hDq]
    exact (eLpNorm_restrict_le X 4 volume W).trans h
  have hf : (scalarConstant : ℝ≥0∞) * eLpNorm Dq 2 (domainMeasure W) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp Dq).eLpNorm_lt_top.ne
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, Lp.norm_def] using
    ENNReal.toReal_mono hf hl

end Matrices

end
end YangMillsUniqueness.Spatial.CovariantKatoSobolev
