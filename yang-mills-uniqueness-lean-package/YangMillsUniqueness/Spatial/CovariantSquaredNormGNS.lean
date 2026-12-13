import YangMillsUniqueness.Spatial.CovariantKatoSobolev
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Covariant four-dimensional interpolation from the literal squared norm.
The scalar is C1 at zeros. Connection actions cancel by skewness; no bound
on their size is used. -/
namespace YangMillsUniqueness.Spatial.CovariantSquaredNormGNS
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open CovariantKatoSobolev
open scoped Topology ENNReal NNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (2 : ℝ≥0∞) 4 (4/3) := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by
    rw [ENNReal.inv_ne_top,ENNReal.div_ne_zero]
    norm_num)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def squaredNorm (X : Domain → E) (x : Domain) : ℝ := ‖X x‖^2

theorem squaredNorm_smooth (X : Domain → E) (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (squaredNorm X) := hX.norm_sq ℝ

omit [InnerProductSpace ℝ E] in
theorem squaredNorm_compact (X : Domain → E) (hc : HasCompactSupport X) :
    HasCompactSupport (squaredNorm X) := hc.comp_left (g := fun v : E => ‖v‖^2) (by simp)

theorem squaredNorm_derivative (X : Domain → E) (hX : ContDiff ℝ 1 X) (x v : Domain) :
    fderiv ℝ (squaredNorm X) x v=2*inner ℝ (X x) (fderiv ℝ X x v) := by
  rw [show squaredNorm X=(fun y => ‖X y‖^2) from rfl,
    ((hX.differentiable (by simp) x).hasFDerivAt.norm_sq).fderiv]
  rw [two_smul,add_apply]
  simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  ring

theorem squaredNorm_direction_le (X : Domain → E) (hX : ContDiff ℝ 1 X)
    (K : Domain → Fin 4 → E →L[ℝ] E)
    (hK : ∀ x n,inner ℝ (X x) (K x n (X x))=0) (x : Domain) (n : Fin 4) :
    abs (fderiv ℝ (squaredNorm X) x (EuclideanSpace.basisFun (Fin 4) ℝ n))≤
      2*‖X x‖*‖rows X K x n‖ := by
  have hi : inner ℝ (X x) (fderiv ℝ X x (EuclideanSpace.basisFun (Fin 4) ℝ n))=
      inner ℝ (X x) (rows X K x n) := by
    simp only [rows,PiLp.toLp_apply,inner_add_right,hK,add_zero]
  rw [squaredNorm_derivative X hX,hi,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)).trans_eq (by ring)

theorem squaredNorm_fderiv_le (X : Domain → E) (hX : ContDiff ℝ 1 X)
    (K : Domain → Fin 4 → E →L[ℝ] E)
    (hK : ∀ x n,inner ℝ (X x) (K x n (X x))=0) (x : Domain) :
    ‖fderiv ℝ (squaredNorm X) x‖≤2*‖X x‖*‖rows X K x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ ∑ n : Fin 4,‖fderiv ℝ (squaredNorm X) x (EuclideanSpace.basisFun (Fin 4) ℝ n)‖^2 :=
      BallPoincare.opNorm_sq_le_orthonormal_sum (EuclideanSpace.basisFun (Fin 4) ℝ) _
    _ ≤ ∑ n : Fin 4,(2*‖X x‖*‖rows X K x n‖)^2 :=
      Finset.sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [Real.norm_eq_abs] using squaredNorm_direction_le X hX K hK x n) 2)
    _ = _ := by
      simp only [mul_pow,←Finset.mul_sum,PiLp.norm_sq_eq_of_L2]

/-- The scalar Sobolev constant for p=4/3 and p*=2 on actual R4. -/
def sobolevConstant : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Domain) (4/3)
def interpolationConstant : ℝ≥0 := 2*sobolevConstant

theorem squaredNorm_sobolev (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    eLpNorm (squaredNorm X) 2 volume≤sobolevConstant*eLpNorm (fderiv ℝ (squaredNorm X)) (4/3) volume := by
  simpa only [sobolevConstant,NNReal.coe_div,NNReal.coe_ofNat,
    ENNReal.coe_div (by norm_num : (3 : ℝ≥0)≠0),ENNReal.coe_ofNat] using
    (eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := (volume : Measure Domain))
      (squaredNorm_smooth X hX) (squaredNorm_compact X hc)
      (p := (4/3 : ℝ≥0)) (p' := (2 : ℝ≥0)) (by rw [←NNReal.coe_le_coe]; norm_num) (by simp [Domain]) (by norm_num [Domain]))

omit [InnerProductSpace ℝ E] in
theorem squaredNorm_eLpNorm (X : Domain → E) (hXm : AEStronglyMeasurable X volume) :
    eLpNorm (squaredNorm X) 2 volume=(eLpNorm X 4 volume)^2 := by
  change eLpNorm (fun x => ‖X x‖^2) 2 volume=(eLpNorm X 4 volume)^2
  simpa only [Real.rpow_two,ENNReal.ofReal_ofNat,ENNReal.rpow_two,show (2 : ℝ≥0∞)*2=4 by norm_num] using
    (eLpNorm_norm_rpow (μ := (volume : Measure Domain)) (p := 2) (q := (2 : ℝ)) X hXm (by norm_num))

/-- Actual scalar Sobolev and Holder (2,4,4/3) give covariant interpolation.
Only the genuine measurability of the literal rows is required here. -/
theorem eLpNorm_four_sq_le (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E)
    (hK : ∀ x n,inner ℝ (X x) (K x n (X x))=0)
    (hD : AEStronglyMeasurable (rows X K) volume) :
    (eLpNorm X 4 volume)^2≤ interpolationConstant*eLpNorm X 2 volume*eLpNorm (rows X K) 4 volume := by
  have hh : eLpNorm (fun x => ‖X x‖*‖rows X K x‖) (4/3) volume≤
      eLpNorm X 2 volume*eLpNorm (rows X K) 4 volume := by
    simpa only [Pi.smul_apply,Pi.mul_def,smul_eq_mul,
      eLpNorm_norm X hX.continuous.aestronglyMeasurable, eLpNorm_norm _ hD] using
      (eLpNorm_smul_le_mul_eLpNorm (p := (2 : ℝ≥0∞)) (q := 4) (r := 4/3)
        hX.continuous.aestronglyMeasurable.norm hD.norm)
  have htwo : eLpNorm (fun x => 2*‖X x‖*‖rows X K x‖) (4/3) volume=
      2*eLpNorm (fun x => ‖X x‖*‖rows X K x‖) (4/3) volume := by
    have he : (2 : ℝ) • (fun x => ‖X x‖*‖rows X K x‖)=(fun x => 2*‖X x‖*‖rows X K x‖) := by
      funext x
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [←he,eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : 0≤(2 : ℝ))]
    norm_num
  calc
    _ = eLpNorm (squaredNorm X) 2 volume := (squaredNorm_eLpNorm X hX.continuous.aestronglyMeasurable).symm
    _ ≤ _ := squaredNorm_sobolev X hX hc
    _ ≤ sobolevConstant*eLpNorm (fun x => 2*‖X x‖*‖rows X K x‖) (4/3) volume :=
      mul_le_mul_right (eLpNorm_mono
        ((squaredNorm_smooth X hX).continuous_fderiv (by simp)).aestronglyMeasurable (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*‖X x‖*‖rows X K x‖)]
        exact squaredNorm_fderiv_le X hX K hK x)) _
    _ ≤ sobolevConstant*(2*(eLpNorm X 2 volume*eLpNorm (rows X K) 4 volume)) := by
      rw [htwo]
      exact mul_le_mul_right (mul_le_mul_right hh 2) _
    _ = _ := by
      simp only [interpolationConstant,ENNReal.coe_mul,ENNReal.coe_ofNat]
      ring

theorem norm_class_four_sq_le (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E)
    (hK : ∀ x n,inner ℝ (X x) (K x n (X x))=0)
    (Xtwo : Lp E 2 (volume : Measure Domain)) (Xfour : Lp E 4 (volume : Measure Domain))
    (Dfour : Lp (PiLp 2 (fun _ : Fin 4 => E)) 4 (volume : Measure Domain))
    (hXtwo : Xtwo =ᵐ[volume] X) (hXfour : Xfour =ᵐ[volume] X) (hDfour : Dfour =ᵐ[volume] rows X K) :
    ‖Xfour‖^2≤(interpolationConstant : ℝ)*‖Xtwo‖*‖Dfour‖ := by
  have h := eLpNorm_four_sq_le X hX hc K hK ((Lp.aestronglyMeasurable Dfour).congr hDfour)
  rw [←eLpNorm_congr_ae hXfour,←eLpNorm_congr_ae hXtwo,←eLpNorm_congr_ae hDfour] at h
  have hf : (interpolationConstant : ℝ≥0∞)*eLpNorm Xtwo 2 volume*eLpNorm Dfour 4 volume≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp Xtwo).eLpNorm_lt_top.ne)
      (Lp.memLp Dfour).eLpNorm_lt_top.ne
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.coe_toReal,Lp.norm_def] using ENNReal.toReal_mono hf h

theorem rows_zero_off (X : Domain → E) (K : Domain → Fin 4 → E →L[ℝ] E)
    {x : Domain} (hx : x∉tsupport X) : rows X K x=0 := by
  have hz : X x=0 := image_eq_zero_of_notMem_tsupport hx
  have hd : fderiv ℝ X x=0 := fderiv_of_notMem_tsupport ℝ hx
  ext n
  simp only [rows,PiLp.toLp_apply,hz,hd,zero_apply,map_zero,add_zero,PiLp.zero_apply]

/-- Local regularity of K on the support neighborhood suffices for actual
row continuity; the connection can be arbitrary outside that neighborhood. -/
theorem rows_continuous_on_support {U : Set Domain} (hU : IsOpen U)
    (X : Domain → E) (hX : ContDiff ℝ 1 X) (K : Domain → Fin 4 → E →L[ℝ] E)
    (hK : ∀ n,ContinuousOn (fun x => K x n) U) (hSupp : tsupport X⊆U) : Continuous (rows X K) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x∈U
  · exact (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr (fun n =>
      (((hX.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt).add
        ((hK n).continuousAt (hU.mem_nhds hx) |>.clm_apply hX.continuous.continuousAt)))
  · have hn : x∉tsupport X := fun h => hx (hSupp h)
    have he : rows X K =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport X).isOpen_compl.mem_nhds hn] with y hy
      exact rows_zero_off X K hy
    exact continuousAt_const.congr_of_eventuallyEq he

/-- Genuine native value classes exist directly from C1 compact support. -/
def valueTwo (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) : Lp E 2 (volume : Measure Domain) :=
  (hX.continuous.memLp_of_hasCompactSupport hc).toLp X

def valueFour (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) : Lp E 4 (volume : Measure Domain) :=
  (hX.continuous.memLp_of_hasCompactSupport hc).toLp X

theorem valueTwo_ae (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    valueTwo X hX hc =ᵐ[volume] X := MemLp.coeFn_toLp _

theorem valueFour_ae (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    valueFour X hX hc =ᵐ[volume] X := MemLp.coeFn_toLp _

theorem rows_memLp_four_on {U : Set Domain} (hU : IsOpen U)
    (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hK : ∀ n,ContinuousOn (fun x => K x n) U)
    (hSupp : tsupport X⊆U) : MemLp (rows X K) 4 (volume : Measure Domain) :=
  (rows_continuous_on_support hU X hX K hK hSupp).memLp_of_hasCompactSupport (rows_compact X hc K)

def rowsFourOn {U : Set Domain} (hU : IsOpen U)
    (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hK : ∀ n,ContinuousOn (fun x => K x n) U)
    (hSupp : tsupport X⊆U) : Lp (PiLp 2 (fun _ : Fin 4 => E)) 4 (volume : Measure Domain) :=
  (rows_memLp_four_on hU X hX hc K hK hSupp).toLp (rows X K)

theorem rowsFourOn_ae {U : Set Domain} (hU : IsOpen U)
    (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hK : ∀ n,ContinuousOn (fun x => K x n) U)
    (hSupp : tsupport X⊆U) : rowsFourOn hU X hX hc K hK hSupp =ᵐ[volume] rows X K := MemLp.coeFn_toLp _

/-- No GNS or coercivity bound is assumed: all displayed Lp classes are
constructed from the compact field and the locally regular skew connection. -/
theorem norm_valueFour_sq_le_on {U : Set Domain} (hU : IsOpen U)
    (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hKc : ∀ n,ContinuousOn (fun x => K x n) U)
    (hKs : ∀ x∈U,∀ n v,inner ℝ v (K x n v)=0) (hSupp : tsupport X⊆U) :
    ‖valueFour X hX hc‖^2≤(interpolationConstant : ℝ)*‖valueTwo X hX hc‖*‖rowsFourOn hU X hX hc K hKc hSupp‖ := by
  have hself (x : Domain) (n : Fin 4) : inner ℝ (X x) (K x n (X x))=0 := by
    by_cases hx : x∈U
    · exact hKs x hx n (X x)
    · have hz : X x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hSupp h))
      rw [hz,inner_zero_left]
  exact norm_class_four_sq_le X hX hc K hself (valueTwo X hX hc) (valueFour X hX hc)
    (rowsFourOn hU X hX hc K hKc hSupp) (valueTwo_ae X hX hc) (valueFour_ae X hX hc)
    (rowsFourOn_ae hU X hX hc K hKc hSupp)

/-- The fourth-power form used for curvature-reaction absorption. -/
theorem norm_valueFour_four_le_on {U : Set Domain} (hU : IsOpen U)
    (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hKc : ∀ n,ContinuousOn (fun x => K x n) U)
    (hKs : ∀ x∈U,∀ n v,inner ℝ v (K x n v)=0) (hSupp : tsupport X⊆U) :
    ‖valueFour X hX hc‖^4≤(interpolationConstant : ℝ)^2*‖valueTwo X hX hc‖^2*
      ‖rowsFourOn hU X hX hc K hKc hSupp‖^2 := by
  calc
    _ = (‖valueFour X hX hc‖^2)^2 := by ring
    _ ≤ ((interpolationConstant : ℝ)*‖valueTwo X hX hc‖*‖rowsFourOn hU X hX hc K hKc hSupp‖)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (norm_valueFour_sq_le_on hU X hX hc K hKc hKs hSupp) 2
    _ = _ := by ring

/-- Genuine source-local native classes on W represent the SAME compact
field and rows. All three norms are transported with their exact supports. -/
theorem norm_local_class_four_sq_le {U W : Set Domain} (hU : IsOpen U)
    (X : Domain → E) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E) (hKc : ∀ n,ContinuousOn (fun x => K x n) U)
    (hKs : ∀ x∈U,∀ n v,inner ℝ v (K x n v)=0) (hSupp : tsupport X⊆U) (hW : tsupport X⊆W)
    (Xtwo : Lp E 2 (domainMeasure W)) (Xfour : Lp E 4 (domainMeasure W))
    (Dfour : Lp (PiLp 2 (fun _ : Fin 4 => E)) 4 (domainMeasure W))
    (hXtwo : Xtwo =ᵐ[domainMeasure W] X) (hXfour : Xfour =ᵐ[domainMeasure W] X)
    (hDfour : Dfour =ᵐ[domainMeasure W] rows X K) :
    ‖Xfour‖^2≤(interpolationConstant : ℝ)*‖Xtwo‖*‖Dfour‖ := by
  have hself (x : Domain) (n : Fin 4) : inner ℝ (X x) (K x n (X x))=0 := by
    by_cases hx : x∈U
    · exact hKs x hx n (X x)
    · rw [show X x=0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hSupp h)),inner_zero_left]
  have h := eLpNorm_four_sq_le X hX hc K hself
    (rows_continuous_on_support hU X hX K hKc hSupp).aestronglyMeasurable
  have hxs : Function.support X⊆W := (subset_tsupport X).trans hW
  have hds : Function.support (rows X K)⊆W := by
    intro x hx
    by_contra hn
    exact hx (rows_zero_off X K (fun h => hn (hW h)))
  rw [←eLpNorm_restrict_eq_of_support_subset (μ := (volume : Measure Domain)) (p := 4)
      hX.continuous.aestronglyMeasurable hxs,
    ←eLpNorm_restrict_eq_of_support_subset (μ := (volume : Measure Domain)) (p := 2)
      hX.continuous.aestronglyMeasurable hxs,
    ←eLpNorm_restrict_eq_of_support_subset (μ := (volume : Measure Domain)) (p := 4)
      (rows_continuous_on_support hU X hX K hKc hSupp).aestronglyMeasurable hds] at h
  change eLpNorm X 4 (domainMeasure W)^2≤
    (interpolationConstant : ℝ≥0∞)*eLpNorm X 2 (domainMeasure W)*eLpNorm (rows X K) 4 (domainMeasure W) at h
  rw [←eLpNorm_congr_ae hXfour,←eLpNorm_congr_ae hXtwo,←eLpNorm_congr_ae hDfour] at h
  have hf : (interpolationConstant : ℝ≥0∞)*eLpNorm Xtwo 2 (domainMeasure W)*eLpNorm Dfour 4 (domainMeasure W)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp Xtwo).eLpNorm_lt_top.ne)
      (Lp.memLp Dfour).eLpNorm_lt_top.ne
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.coe_toReal,Lp.norm_def] using ENNReal.toReal_mono hf h

end
end YangMillsUniqueness.Spatial.CovariantSquaredNormGNS
