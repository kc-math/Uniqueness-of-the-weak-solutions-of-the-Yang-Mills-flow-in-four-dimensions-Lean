import YangMillsUniqueness.Spatial.MatrixH1Restriction
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-! A finite actual open cover controls the full matrix H1 norm using
ONLY SAME-value agreement. Gradient agreement is derived by genuine
weak-gradient uniqueness on the intersections. -/
namespace YangMillsUniqueness.Spatial.FiniteMatrixH1CoverComparison
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem integral_le_sum_inter {κ : Type*} [Fintype κ] (U : Set Domain) (hU : MeasurableSet U)
    (W : κ→Set Domain) (hW : ∀ a,MeasurableSet (W a)) (hcover : ∀ x∈U,∃ a,x∈W a)
    (f : Domain→ℝ) (hf : Integrable f (domainMeasure U)) (hpos : ∀ x,0≤f x) :
    (∫ x,f x ∂domainMeasure U)≤∑ a : κ,∫ x,f x ∂domainMeasure (U∩W a) := by
  classical
  have hi (a : κ) : Integrable ((W a).indicator f) (domainMeasure U) := hf.indicator (hW a)
  have hp : ∀ᵐ x ∂domainMeasure U,f x≤∑ a : κ,(W a).indicator f x := by
    filter_upwards [ae_restrict_mem hU] with x hx
    obtain ⟨a,ha⟩ := hcover x hx
    calc
      f x=(W a).indicator f x := (indicator_of_mem ha f).symm
      _≤_ := Finset.single_le_sum (fun a _=>indicator_nonneg (fun x _=>hpos x) _) (Finset.mem_univ a)
  have h := integral_mono_ae hf (integrable_finsetSum _ (fun a _=>hi a)) hp
  rw [integral_finsetSum _ (fun a _=>hi a)] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator (hW a)]
  simp only [domainMeasure,Measure.restrict_restrict (hW a),inter_comm]

variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

def density (z : weakGraph (rank := rank) U) (x : Domain) : ℝ :=
  ‖MatrixH1Restriction.value U z x‖^2+‖MatrixH1Restriction.gradient U z x‖^2

theorem density_nonneg (z : weakGraph (rank := rank) U) (x : Domain) : 0≤density U z x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem density_integrable (z : weakGraph (rank := rank) U) : Integrable (density U z) (domainMeasure U) :=
  ((Lp.memLp (MatrixH1Restriction.value U z)).integrable_norm_pow (by norm_num)).add
    ((Lp.memLp (MatrixH1Restriction.gradient U z)).integrable_norm_pow (by norm_num))

theorem norm_sq_eq_integral (z : weakGraph (rank := rank) U) :
    ‖z‖^2=∫ x,density U z x ∂domainMeasure U := by
  rw [MatrixH1Restriction.graph_norm_sq,HilbertArrayLp.norm_sq_eq_integral,HilbertArrayLp.norm_sq_eq_integral]
  exact (integral_add ((Lp.memLp (MatrixH1Restriction.value U z)).integrable_norm_pow (by norm_num))
    ((Lp.memLp (MatrixH1Restriction.gradient U z)).integrable_norm_pow (by norm_num))).symm

section Restriction
variable (V : Set Domain) [IsFiniteMeasure (domainMeasure V)] (hVU : V⊆U)

theorem restricted_norm_sq (z : weakGraph (rank := rank) U) :
    ‖MatrixH1Restriction.operator U V hVU z‖^2=∫ x,density U z x ∂domainMeasure V := by
  rw [norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [MatrixH1Restriction.value_ae U V hVU z,MatrixH1Restriction.gradient_ae U V hVU z] with x hv hD
  unfold density
  rw [hv,hD]

omit [IsFiniteMeasure (domainMeasure U)] in
private theorem graph_ext (hV : IsOpen V) (z w : weakGraph (rank := rank) V)
    (hv : MatrixH1Restriction.value V z=MatrixH1Restriction.value V w) : z=w := by
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · exact hv
  · apply LocalWeakGradientUniqueness.weakGradient_unique hV
      (MatrixH1Restriction.value V z) _ _ (MatrixH1Restriction.weak_gradient V z)
    rw [hv]
    exact MatrixH1Restriction.weak_gradient V w

end Restriction

section Cover
variable {κ : Type*} [Fintype κ] (W : κ→Set Domain) [∀ a,IsFiniteMeasure (domainMeasure (W a))]

local instance finite_inter (a : κ) : IsFiniteMeasure (domainMeasure (U∩W a)) :=
  isFiniteMeasure_of_le (domainMeasure U) (Measure.restrict_mono inter_subset_left le_rfl)

omit [Fintype κ] in
theorem restriction_eq (hU : IsOpen U) (hW : ∀ a,IsOpen (W a)) (z : weakGraph (rank := rank) U)
    (w : ∀ a,weakGraph (rank := rank) (W a)) (a : κ)
    (hv : MatrixH1Restriction.value U z=ᵐ[domainMeasure (U∩W a)] MatrixH1Restriction.value (W a) (w a)) :
    MatrixH1Restriction.operator U (U∩W a) inter_subset_left z=
      MatrixH1Restriction.operator (W a) (U∩W a) inter_subset_right (w a) := by
  apply graph_ext (U∩W a) (hU.inter (hW a))
  apply Lp.ext
  filter_upwards [MatrixH1Restriction.value_ae U (U∩W a) inter_subset_left z,
    MatrixH1Restriction.value_ae (W a) (U∩W a) inter_subset_right (w a),hv] with x hz hw he
  exact hz.trans (he.trans hw.symm)

theorem norm_sq_le_sum (hU : IsOpen U) (hW : ∀ a,IsOpen (W a)) (hcover : ∀ x∈U,∃ a,x∈W a)
    (z : weakGraph (rank := rank) U) (w : ∀ a,weakGraph (rank := rank) (W a))
    (hv : ∀ a,MatrixH1Restriction.value U z=ᵐ[domainMeasure (U∩W a)] MatrixH1Restriction.value (W a) (w a)) :
    ‖z‖^2≤∑ a : κ,‖w a‖^2 := by
  rw [norm_sq_eq_integral]
  refine (integral_le_sum_inter U hU.measurableSet W (fun a=>(hW a).measurableSet) hcover
    (density U z) (density_integrable U z) (density_nonneg U z)).trans ?_
  apply Finset.sum_le_sum
  intro a _
  rw [←restricted_norm_sq U (U∩W a) inter_subset_left z,restriction_eq U W hU hW z w a (hv a)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (MatrixH1Restriction.norm_operator_le (W a) (U∩W a) inter_subset_right (w a))

theorem norm_difference_sq_le_sum (hU : IsOpen U) (hW : ∀ a,IsOpen (W a)) (hcover : ∀ x∈U,∃ a,x∈W a)
    (z z' : weakGraph (rank := rank) U) (w w' : ∀ a,weakGraph (rank := rank) (W a))
    (hv : ∀ a,MatrixH1Restriction.value U z=ᵐ[domainMeasure (U∩W a)] MatrixH1Restriction.value (W a) (w a))
    (hv' : ∀ a,MatrixH1Restriction.value U z'=ᵐ[domainMeasure (U∩W a)] MatrixH1Restriction.value (W a) (w' a)) :
    ‖z-z'‖^2≤∑ a : κ,‖w a-w' a‖^2 := by
  apply norm_sq_le_sum U W hU hW hcover (z-z') (fun a=>w a-w' a)
  intro a
  rw [map_sub,map_sub]
  have hμU : domainMeasure (U∩W a)≤domainMeasure U := Measure.restrict_mono inter_subset_left le_rfl
  have hμW : domainMeasure (U∩W a)≤domainMeasure (W a) := Measure.restrict_mono inter_subset_right le_rfl
  filter_upwards [hv a,hv' a,
    (Lp.coeFn_sub (MatrixH1Restriction.value U z) (MatrixH1Restriction.value U z')).filter_mono (ae_mono hμU),
    (Lp.coeFn_sub (MatrixH1Restriction.value (W a) (w a)) (MatrixH1Restriction.value (W a) (w' a))).filter_mono
      (ae_mono hμW)] with x hz hz' hsub hsub'
  rw [hsub,hsub']
  change MatrixH1Restriction.value U z x-MatrixH1Restriction.value U z' x=
    MatrixH1Restriction.value (W a) (w a) x-MatrixH1Restriction.value (W a) (w' a) x
  rw [hz,hz']

theorem cauchy_of_local (hU : IsOpen U) (hW : ∀ a,IsOpen (W a)) (hcover : ∀ x∈U,∃ a,x∈W a)
    (z : ℕ→weakGraph (rank := rank) U) (w : ∀ a,ℕ→weakGraph (rank := rank) (W a))
    (hv : ∀ n a,MatrixH1Restriction.value U (z n)=ᵐ[domainMeasure (U∩W a)] MatrixH1Restriction.value (W a) (w a n))
    (hw : ∀ a,CauchySeq (w a)) : CauchySeq z := by
  have hs : Tendsto (fun n : ℕ×ℕ=>∑ a : κ,‖w a n.1-w a n.2‖^2) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun a (_ : a∈Finset.univ)=>
      ((cauchySeq_iff_tendsto_dist_atTop_0.mp (hw a)).pow 2))
    simpa only [dist_eq_norm,zero_pow (by decide : 2≠0),Finset.sum_const_zero] using h
  have hsq : Tendsto (fun n : ℕ×ℕ=>‖z n.1-z n.2‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun (_ : ℕ×ℕ)=>sq_nonneg _) (fun (n : ℕ×ℕ)=>norm_difference_sq_le_sum U W hU hW hcover
      (z n.1) (z n.2) (fun a=>w a n.1) (fun a=>w a n.2) (hv n.1) (hv n.2)) hs
  have hn : Tendsto (fun n : ℕ×ℕ=>‖z n.1-z n.2‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  exact cauchySeq_iff_tendsto_dist_atTop_0.mpr (by simpa only [dist_eq_norm] using hn)

end Cover
end
end YangMillsUniqueness.Spatial.FiniteMatrixH1CoverComparison
