import YangMillsUniqueness.Geometry.JointSmoothMetricCodifferentialTime
import YangMillsUniqueness.Geometry.MetricCurvatureFlux
import YangMillsUniqueness.Geometry.ChristoffelLowering
import YangMillsUniqueness.Geometry.MetricTensorCovariantCommutation
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The actual full-Christoffel metric codifferential and the existing
determinant-density double inverse-metric flux have the same divergence. -/
namespace YangMillsUniqueness.Geometry.MetricCodifferentialFluxIdentity
noncomputable section
open CoordinateCurvature CoordinateCovariant CoordinateGauge Set Filter
open JointSmoothMetricCodifferentialTime
open JointSmoothCurvatureTimeVariation
open scoped ContDiff Topology BigOperators Matrix
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def determinantMap : ContinuousMultilinearMap ℝ (fun _ : (Fin 4) => (Fin 4) → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

theorem determinantMap_apply (M : Mat) : determinantMap M=M.det := rfl

theorem matrix_of_eq (M : Mat) : Matrix.of M=M := rfl

theorem determinantMap_update (M : Mat) (i : (Fin 4)) (v : (Fin 4) → ℝ) :
    determinantMap (Function.update M i v)=(M.updateRow i v).det := by
  rw [←determinantMap_apply,Matrix.updateRow,matrix_of_eq]

theorem determinantMap_update_sum (M : Mat) (i : (Fin 4)) (v : (Fin 4) → (Fin 4) → ℝ) :
    determinantMap (Function.update M i (∑ j : (Fin 4),v j))=
      ∑ j : (Fin 4),determinantMap (Function.update M i (v j)) :=
  determinantMap.toMultilinearMap.map_update_sum Finset.univ i v M

theorem determinantMap_update_smul (M : Mat) (i : (Fin 4)) (c : ℝ) (v : (Fin 4) → ℝ) :
    determinantMap (Function.update M i (c • v))=
      c*determinantMap (Function.update M i v) :=
  determinantMap.toMultilinearMap.map_update_smul M i c v

theorem determinantMap_update_single (M : Mat) (i j : (Fin 4)) :
    determinantMap (Function.update M i (Pi.single j 1))=M.adjugate j i :=
  (determinantMap_update M i _).trans (Matrix.adjugate_apply M j i).symm

theorem det_update_row (M : Mat) (i : (Fin 4)) (v : (Fin 4) → ℝ) :
    (M.updateRow i v).det=∑ j : (Fin 4),v j*M.adjugate j i := by
  have hv : v=∑ j : (Fin 4),v j • (Pi.single j (1 : ℝ) : (Fin 4) → ℝ) := by
    ext k
    simp [Pi.single_apply]
  rw [←determinantMap_update]
  conv_lhs => rw [hv]
  rw [determinantMap_update_sum]
  simp only [determinantMap_update_smul,determinantMap_update_single]

theorem determinant_linearDeriv (M H : Mat) :
    determinantMap.linearDeriv M H=∑ i : (Fin 4),∑ j : (Fin 4),H i j*M.adjugate j i := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (determinantMap_update M i (H i)).trans (det_update_row M i (H i))

theorem determinant_hasDerivAt (M : ℝ → Mat) (H : Mat) {t : ℝ}
    (hM : HasDerivAt M H t) :
    HasDerivAt (fun s => (M s).det)
      (∑ i : (Fin 4),∑ j : (Fin 4),H i j*(M t).adjugate j i) t := by
  have h := (determinantMap.hasFDerivAt (M t)).comp_hasDerivAt t hM
  simpa only [Function.comp_def,determinantMap_apply,determinant_linearDeriv] using h

theorem inverse_derivative_algebra (M H J : Mat) (hM : IsUnit M.det)
    (he : H*M⁻¹+M*J=0) : J= -M⁻¹*H*M⁻¹ := by
  have h := congrArg (fun N : Mat => M⁻¹*N) he
  rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hM,Matrix.one_mul,Matrix.mul_zero] at h
  have hh : J= -(M⁻¹*H*M⁻¹) := eq_neg_of_add_eq_zero_right h
  simpa only [Matrix.neg_mul,Matrix.mul_neg] using hh

theorem line_hasDerivAt {f : EuclideanFour → ℝ} {x : EuclideanFour}
    (hf : DifferentiableAt ℝ f x) (v : EuclideanFour) :
    HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa only [Pi.add_def,id_eq,zero_add,one_smul] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x+(0 : ℝ) • v) := by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hl

def directional (g : EuclideanFour → Mat) (x v : EuclideanFour) : Mat :=
  fun i j => fderiv ℝ (fun y => g y i j) x v

theorem matrix_line_hasDerivAt (g : EuclideanFour → Mat) {x : EuclideanFour}
    (hg : ∀ i j,DifferentiableAt ℝ (fun y => g y i j) x) (v : EuclideanFour) :
    HasDerivAt (fun s : ℝ => g (x+s • v)) (directional g x v) 0 :=
  hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (fun j => line_hasDerivAt (hg i j) v))

theorem adjugate_eq_det_mul_inverse (M : Mat) (hM : IsUnit M.det) (i j : (Fin 4)) :
    M.adjugate i j=M.det*M⁻¹ i j := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv']
  change M.adjugate i j=M.det*((M.det)⁻¹*M.adjugate i j)
  rw [←mul_assoc,mul_inv_cancel₀ (isUnit_iff_ne_zero.mp hM),one_mul]

theorem determinant_hasDerivAt_trace (M : ℝ → Mat) (H : Mat) {t : ℝ}
    (hM : HasDerivAt M H t) (hinv : IsUnit (M t).det) :
    HasDerivAt (fun s => (M s).det)
      ((M t).det*(∑ i : (Fin 4),∑ j : (Fin 4),(M t)⁻¹ j i*H i j)) t := by
  convert determinant_hasDerivAt M H hM using 1
  simp only [Finset.mul_sum,adjugate_eq_det_mul_inverse (M t) hinv]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem inverse_directional (g : EuclideanFour → Mat) {x : EuclideanFour}
    (hg : ∀ i j,DifferentiableAt ℝ (fun y => g y i j) x)
    (hi : ∀ i j,DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x)
    (hdet : IsUnit (g x).det) (v : EuclideanFour) :
    directional (fun y => (g y)⁻¹) x v= -(g x)⁻¹*directional g x v*(g x)⁻¹ := by
  apply inverse_derivative_algebra _ _ _ hdet
  have hprod : HasDerivAt (fun s : ℝ => g (x+s • v)*(g (x+s • v))⁻¹)
      (directional g x v*(g x)⁻¹+g x*directional (fun y => (g y)⁻¹) x v) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (line_hasDerivAt (hg i k) v).mul (line_hasDerivAt (hi k j) v))
    simpa only [Matrix.mul_apply,Matrix.add_apply,directional,Finset.sum_add_distrib,
      Pi.mul_apply,zero_smul,add_zero] using h
  have hg' : DifferentiableAt ℝ g x := differentiableAt_pi.mpr (fun i => differentiableAt_pi.mpr (hg i))
  have hd : ContinuousAt (fun y => (g y).det) x :=
    determinantMap.cont.continuousAt.comp hg'.continuousAt
  have hn := hd.eventually_ne (isUnit_iff_ne_zero.mp hdet)
  have he : (fun s : ℝ => g (x+s • v)*(g (x+s • v))⁻¹)=ᶠ[𝓝 0] fun _ => (1 : Mat) := by
    have hl : Tendsto (fun s : ℝ => x+s • v) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun s : ℝ => x+s • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul,add_zero] using hc.tendsto (0 : ℝ)
    filter_upwards [hl hn] with s hs
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)
  ext i j
  have hij := hasDerivAt_pi.mp (hasDerivAt_pi.mp hprod i) j
  have heij : (fun s : ℝ => (g (x+s • v)*(g (x+s • v))⁻¹) i j)=ᶠ[𝓝 0]
      fun _ => (1 : Mat) i j :=
    he.mono (fun _s hs => congrArg (fun M : Mat => M i j) hs)
  exact (hij.congr_of_eventuallyEq heij.symm).unique (hasDerivAt_const 0 ((1 : Mat) i j))

open MetricChristoffelCurvature

theorem metric_compatibility (g : MetricField) (hsym : ∀ y i j,g y i j=g y j i)
    (x : EuclideanFour) (hdet : IsUnit (g x).det) (n a b : (Fin 4)) :
    metricDerivative g x n a b=
      (∑ l : (Fin 4),g x b l*christoffel g x l n a)+
        ∑ l : (Fin 4),g x a l*christoffel g x l n b := by
  have h₁ := congrFun (ChristoffelLowering.lower g x hdet n a) b
  have h₂ := congrFun (ChristoffelLowering.lower g x hdet n b) a
  simp only [Matrix.mulVec,dotProduct,ChristoffelKoszulAlgebra.koszul] at h₁ h₂
  rw [h₁,h₂,metricDerivative_sym g hsym x n b a]
  ring

def gammaMatrix (g : MetricField) (x : EuclideanFour) (n : (Fin 4)) : Mat :=
  fun a b => christoffel g x a n b

theorem metric_compatibility_matrix (g : MetricField) (hsym : ∀ y i j,g y i j=g y j i)
    (x : EuclideanFour) (hdet : IsUnit (g x).det) (n : (Fin 4)) :
    directional g x (EuclideanSpace.basisFun (Fin 4) ℝ n)=
      (gammaMatrix g x n)ᵀ*g x+g x*gammaMatrix g x n := by
  ext a b
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  have he := metric_compatibility g hsym x hdet n a b
  change metricDerivative g x n a b=_
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  simp only [gammaMatrix,Matrix.transpose_apply]
  rw [hsym x l b,mul_comm]

theorem inverse_compatibility_algebra (M G : Mat) (hM : IsUnit M.det) :
    -M⁻¹*(Gᵀ*M+M*G)*M⁻¹= -M⁻¹*Gᵀ-G*M⁻¹ := by
  calc
    _ = -(M⁻¹*Gᵀ*(M*M⁻¹)+(M⁻¹*M)*G*M⁻¹) := by noncomm_ring
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ hM,Matrix.nonsing_inv_mul _ hM,
        Matrix.mul_one,Matrix.one_mul]
      noncomm_ring

theorem inverse_compatibility_of_derivative (M D J G : Mat) (hM : IsUnit M.det)
    (hj : J= -M⁻¹*D*M⁻¹) (hd : D=Gᵀ*M+M*G) :
    J= -M⁻¹*Gᵀ-G*M⁻¹ := by
  rw [hj,hd]
  exact inverse_compatibility_algebra M G hM

theorem inverse_metric_compatibility (g : MetricField) (hsym : ∀ y i j,g y i j=g y j i)
    {x : EuclideanFour} (hg : ∀ i j,DifferentiableAt ℝ (fun y => g y i j) x)
    (hi : ∀ i j,DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x)
    (hdet : IsUnit (g x).det) (n : (Fin 4)) :
    directional (fun y => (g y)⁻¹) x (EuclideanSpace.basisFun (Fin 4) ℝ n)=
      -(g x)⁻¹*(gammaMatrix g x n)ᵀ-gammaMatrix g x n*(g x)⁻¹ := by
  exact inverse_compatibility_of_derivative (g x)
    (directional g x (EuclideanSpace.basisFun (Fin 4) ℝ n))
    (directional (fun y => (g y)⁻¹) x (EuclideanSpace.basisFun (Fin 4) ℝ n))
    (gammaMatrix g x n) hdet
    (inverse_directional g hg hi hdet (EuclideanSpace.basisFun (Fin 4) ℝ n))
    (metric_compatibility_matrix g hsym x hdet n)

theorem trace_inverse_compatibility_algebra (M G : Mat) (hM : IsUnit M.det) :
    Matrix.trace (M⁻¹*(Gᵀ*M+M*G))=2*Matrix.trace G := by
  rw [Matrix.mul_add,Matrix.trace_add,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hM,Matrix.one_mul]
  rw [Matrix.trace_mul_cycle,Matrix.mul_nonsing_inv _ hM,Matrix.one_mul,Matrix.trace_transpose]
  ring

theorem trace_metric_derivative (g : MetricField) (hsym : ∀ y i j,g y i j=g y j i)
    (x : EuclideanFour) (hdet : IsUnit (g x).det) (n : (Fin 4)) :
    (∑ i : (Fin 4),∑ j : (Fin 4),(g x)⁻¹ j i*metricDerivative g x n i j)=
      2*Matrix.trace (gammaMatrix g x n) := by
  have hsum : (∑ i : (Fin 4),∑ j : (Fin 4),(g x)⁻¹ j i*metricDerivative g x n i j)=
      Matrix.trace (directional g x (EuclideanSpace.basisFun (Fin 4) ℝ n)*(g x)⁻¹) := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,directional,metricDerivative]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [hsum,Matrix.trace_mul_comm,metric_compatibility_matrix g hsym x hdet]
  exact trace_inverse_compatibility_algebra (g x) (gammaMatrix g x n) hdet

theorem density_line_hasDerivAt (g : MetricField) (hsym : ∀ y i j,g y i j=g y j i)
    {x : EuclideanFour} (hg : ∀ i j,DifferentiableAt ℝ (fun y => g y i j) x)
    (hpos : 0<(g x).det) (n : (Fin 4)) :
    HasDerivAt (fun s : ℝ => ChartMetricGram.density g
      (x+s • EuclideanSpace.basisFun (Fin 4) ℝ n))
      (ChartMetricGram.density g x*Matrix.trace (gammaMatrix g x n)) 0 := by
  have hdet : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hpos.ne'
  have hd := determinant_hasDerivAt_trace _ _ (matrix_line_hasDerivAt g hg
    (EuclideanSpace.basisFun (Fin 4) ℝ n)) (by simpa only [zero_smul,add_zero] using hdet)
  simp only [zero_smul,add_zero] at hd
  have htrace := trace_metric_derivative g hsym x hdet n
  change (∑ i : (Fin 4),∑ j : (Fin 4),(g x)⁻¹ j i*
    directional g x (EuclideanSpace.basisFun (Fin 4) ℝ n) i j)=_ at htrace
  rw [htrace] at hd
  have h := hd.sqrt (by simpa only [zero_smul,add_zero] using hpos.ne')
  simp only [zero_smul,add_zero] at h
  change HasDerivAt (fun s : ℝ => Real.sqrt ((g
    (x+s • EuclideanSpace.basisFun (Fin 4) ℝ n)).det)) _ 0
  apply h.congr_deriv
  change (g x).det * (2*Matrix.trace (gammaMatrix g x n)) /
    (2*Real.sqrt ((g x).det)) =
    Real.sqrt ((g x).det)*Matrix.trace (gammaMatrix g x n)
  have hs := Real.sq_sqrt hpos.le
  have hp := Real.sqrt_pos.mpr hpos
  field_simp [hp.ne']
  nlinarith [congrArg (fun q : ℝ => q*Matrix.trace (gammaMatrix g x n)) hs]

def inverseVariation (H : Mat) (Γ : Fin 4 → Mat) (n a b : Fin 4) : ℝ :=
  (-H*(Γ n)ᵀ-Γ n*H) a b

theorem inverseVariation_explicit (H : Mat) (Γ : Fin 4 → Mat) (n a b : Fin 4) :
    inverseVariation H Γ n a b=
      -(∑ l : Fin 4,H a l*Γ n b l)-∑ l : Fin 4,Γ n a l*H l b := by
  simp only [inverseVariation,Matrix.sub_apply,Matrix.mul_apply,Matrix.neg_apply,
    Matrix.transpose_apply,neg_mul]

def coefficientVariation (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat) (n i k j l : Fin 4) : ℝ :=
  (ρ*Matrix.trace (Γ n))*(H i j*H k l)+
    ρ*(inverseVariation H Γ n i j*H k l+H i j*inverseVariation H Γ n k l)

theorem coefficientVariation_explicit (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (n i k j l : Fin 4) : coefficientVariation ρ H Γ n i k j l=
      ρ*∑ a : Fin 4,(Γ n a a*H i j*H k l-H i a*Γ n j a*H k l-
        Γ n i a*H a j*H k l-H i j*H k a*Γ n l a-H i j*Γ n k a*H a l) := by
  unfold coefficientVariation
  calc
    _ = ρ*(Matrix.trace (Γ n)*H i j*H k l+
        inverseVariation H Γ n i j*H k l+H i j*inverseVariation H Γ n k l) := by ring
    _ = _ := by
      congr 1
      simp only [inverseVariation_explicit,Matrix.trace,Matrix.diag,neg_mul,mul_neg,
        sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum]
      simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring

theorem trace_coefficient_cancel (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (i k l : Fin 4) :
    (∑ n : Fin 4,∑ a : Fin 4,Γ n a a*H i n*H k l)=
      ∑ n : Fin 4,∑ a : Fin 4,H i a*Γ n n a*H k l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  rw [hΓ a n n]
  ring

theorem coefficientVariation_divergence (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (i k l : Fin 4) :
    (∑ n : Fin 4,coefficientVariation ρ H Γ n i k n l)=
      -ρ*∑ n : Fin 4,∑ a : Fin 4,(Γ n i a*H a n*H k l+
        H i n*Γ n k a*H a l+H i n*H k a*Γ n l a) := by
  simp only [coefficientVariation_explicit,←Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,neg_mul]
  rw [trace_coefficient_cancel H Γ hΓ i k l]
  ring

section FiniteTensorAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

omit [Module ℝ V] in
theorem sum_reverse_three (f : Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4,∑ k : Fin 4,∑ a : Fin 4,f i k a)=
      ∑ a : Fin 4,∑ k : Fin 4,∑ i : Fin 4,f i k a := by
  calc
    _ = ∑ k : Fin 4,∑ i : Fin 4,∑ a : Fin 4,f i k a := Finset.sum_comm
    _ = ∑ k : Fin 4,∑ a : Fin 4,∑ i : Fin 4,f i k a :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

omit [Module ℝ V] in
theorem sum_first_last_three (f : Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,f n i k)=
      ∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,f n i k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

omit [Module ℝ V] in
theorem sum_two_two (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,f i k n a)=
      ∑ n : Fin 4,∑ a : Fin 4,∑ i : Fin 4,∑ k : Fin 4,f i k n a := by
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun z : Fin 4×Fin 4 => fun w : Fin 4×Fin 4 => f z.1 z.2 w.1 w.2)
  simpa only [Fintype.sum_prod_type] using h

def raised (H : Mat) (F : Fin 4 → Fin 4 → V) (n a : Fin 4) : V :=
  ∑ i : Fin 4,∑ k : Fin 4,(H i n*H k a) • F i k

theorem raised_skew (H : Mat) (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i k,F i k= -F k i) (n a : Fin 4) : raised H F n a= -raised H F a n := by
  unfold raised
  rw [Finset.sum_comm]
  simp only [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [hF k i,smul_neg,mul_comm]

theorem symmetric_skew_sum_zero (Γ : Fin 4 → Mat) (hΓ : ∀ n a b,Γ n a b=Γ b a n)
    (F : Fin 4 → Fin 4 → V) (hF : ∀ n a,F n a= -F a n) (l : Fin 4) :
    (∑ n : Fin 4,∑ a : Fin 4,Γ n l a • F n a)=0 := by
  let S : V := ∑ n : Fin 4,∑ a : Fin 4,Γ n l a • F n a
  have he : S= -S := by
    calc
      _ = ∑ n : Fin 4,∑ a : Fin 4,Γ a l n • F a n := Finset.sum_comm
      _ = ∑ n : Fin 4,∑ a : Fin 4,-(Γ n l a • F n a) := by
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro a _
        rw [hΓ a l n]
        exact (congrArg (fun q : V => Γ n l a • q) (hF a n)).trans (smul_neg _ _)
      _ = -S := by simp only [S,Finset.sum_neg_distrib]
  have hs : (2 : ℝ) • S=0 := by
    rw [two_smul]
    exact (congrArg (fun q : V => q+S) he).trans (neg_add_cancel S)
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

theorem first_slot_reindex (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (F : Fin 4 → Fin 4 → V) (l : Fin 4) :
    (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) •
      (∑ a : Fin 4,Γ n a i • F a k))=
      ∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,
        (ρ*(Γ n i a*H a n*H k l)) • F i k := by
  simp only [Finset.smul_sum,smul_smul]
  calc
    _ = ∑ n : Fin 4,∑ a : Fin 4,∑ k : Fin 4,∑ i : Fin 4,
        ((ρ*(H i n*H k l))*Γ n a i) • F a k :=
      Finset.sum_congr rfl (fun n _ => sum_reverse_three (fun i k a =>
        ((ρ*(H i n*H k l))*Γ n a i) • F a k))
    _ = ∑ a : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ i : Fin 4,
        ((ρ*(H i n*H k l))*Γ n a i) • F a k :=
      sum_first_last_three (fun n a k => ∑ i : Fin 4,((ρ*(H i n*H k l))*Γ n a i) • F a k)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      ring

theorem second_slot_reindex (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (F : Fin 4 → Fin 4 → V) (l : Fin 4) :
    (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) •
      (∑ a : Fin 4,Γ n a k • F i a))=
      ∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,
        (ρ*(H i n*Γ n k a*H a l)) • F i k := by
  simp only [Finset.smul_sum,smul_smul]
  calc
    _ = ∑ n : Fin 4,∑ i : Fin 4,∑ a : Fin 4,∑ k : Fin 4,
        ((ρ*(H i n*H k l))*Γ n a k) • F i a :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ i : Fin 4,∑ a : Fin 4,∑ n : Fin 4,∑ k : Fin 4,
        ((ρ*(H i n*H k l))*Γ n a k) • F i a :=
      sum_first_last_three (fun n i a => ∑ k : Fin 4,((ρ*(H i n*H k l))*Γ n a k) • F i a)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      ring

theorem output_slot_zero (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i k,F i k= -F k i) (l : Fin 4) :
    (∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,
      (ρ*(H i n*H k a*Γ n l a)) • F i k)=0 := by
  have he : (∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,
      (ρ*(H i n*H k a*Γ n l a)) • F i k)=
      ρ • (∑ n : Fin 4,∑ a : Fin 4,Γ n l a • raised H F n a) := by
    rw [sum_two_two]
    simp only [raised,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ring
  rw [he,symmetric_skew_sum_zero Γ hΓ (raised H F) (raised_skew H F hF) l,smul_zero]

theorem coefficient_lower_contract (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i k,F i k= -F k i) (l : Fin 4) :
    (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,coefficientVariation ρ H Γ n i k n l • F i k)=
      -(∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) •
        (∑ a : Fin 4,Γ n a i • F a k))-
      ∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) •
        (∑ a : Fin 4,Γ n a k • F i a) := by
  calc
    _ = ∑ i : Fin 4,∑ k : Fin 4,(∑ n : Fin 4,coefficientVariation ρ H Γ n i k n l) • F i k := by
      rw [sum_first_last_three]
      simp only [Finset.sum_smul]
    _ = -(∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,
          (ρ*(Γ n i a*H a n*H k l)) • F i k)-
        (∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,
          (ρ*(H i n*Γ n k a*H a l)) • F i k)-
        ∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,
          (ρ*(H i n*H k a*Γ n l a)) • F i k := by
      simp only [coefficientVariation_divergence ρ H Γ hΓ,Finset.mul_sum,
        Finset.sum_add_distrib,mul_add,add_smul,Finset.sum_smul,neg_mul,neg_smul,
        Finset.sum_neg_distrib]
      abel
    _ = _ := by
      rw [←first_slot_reindex ρ H Γ F l,←second_slot_reindex ρ H Γ F l,
        output_slot_zero ρ H Γ hΓ F hF l,sub_zero]

def corrected (Γ : Fin 4 → Mat) (F : Fin 4 → Fin 4 → V)
    (C : Fin 4 → Fin 4 → Fin 4 → V) (n i k : Fin 4) : V :=
  C i k n-(∑ a : Fin 4,Γ n a i • F a k)-∑ a : Fin 4,Γ n a k • F i a

def algebraicFlux (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (F : Fin 4 → Fin 4 → V) (C : Fin 4 → Fin 4 → Fin 4 → V) (l : Fin 4) : V :=
  ∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
    (coefficientVariation ρ H Γ n i k n l • F i k+(ρ*(H i n*H k l)) • C i k n)

theorem algebraicFlux_eq_intrinsic (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i k,F i k= -F k i) (C : Fin 4 → Fin 4 → Fin 4 → V) (l : Fin 4) :
    algebraicFlux ρ H Γ F C l=
      ∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) • corrected Γ F C n i k := by
  simp only [algebraicFlux,Finset.sum_add_distrib]
  rw [coefficient_lower_contract ρ H Γ hΓ F hF l]
  simp only [corrected,smul_sub,Finset.sum_sub_distrib]
  abel

theorem intrinsic_trace_reindex (ρ : ℝ) (H : Mat) (hH : ∀ i n,H i n=H n i)
    (T : Fin 4 → Fin 4 → Fin 4 → V) (l : Fin 4) :
    (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) • T n i k)=
      -ρ • (∑ k : Fin 4,H k l • (-(∑ n : Fin 4,∑ i : Fin 4,H n i • T n i k))) := by
  have hs : (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) • T n i k)=
      ∑ k : Fin 4,∑ n : Fin 4,∑ i : Fin 4,(ρ*(H i n*H k l)) • T n i k :=
    (sum_first_last_three (fun k n i => (ρ*(H i n*H k l)) • T n i k)).symm
  rw [hs]
  simp only [Finset.smul_sum,smul_neg,smul_smul,neg_mul,neg_smul,
    Finset.sum_neg_distrib,neg_neg]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro i _
  rw [hH i n]
  congr 1
  ring

end FiniteTensorAlgebra

section Manifold
open Bundle Manifold MeasureTheory Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  (p : M)

theorem actual_metric_differentiable {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (i j : Fin 4) : DifferentiableAt ℝ (fun y => metric p y i j) x :=
  ((metric_smooth_entry p i j).contDiffAt ((chartAt EuclideanFour p).open_target.mem_nhds hx)).differentiableAt (by simp)

theorem actual_inverse_differentiable {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (i j : Fin 4) : DifferentiableAt ℝ (fun y => (metric p y)⁻¹ i j) x :=
  ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
    (fun _y hy => (metric_posDef p hy).det_pos.ne') i j).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).differentiableAt (by simp)

theorem actual_inverse_variation {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (n a b : Fin 4) :
    fderiv ℝ (fun y => (metric p y)⁻¹ a b) x (EuclideanSpace.basisFun (Fin 4) ℝ n)=
      inverseVariation ((metric p x)⁻¹) (gammaMatrix (metric p) x) n a b :=
  congrArg (fun J : Mat => J a b) (inverse_metric_compatibility (metric p)
    (MetricTensorCovariantCommutation.metric_symmetric p) (actual_metric_differentiable p hx)
      (actual_inverse_differentiable p hx) (isUnit_iff_ne_zero.mpr (metric_posDef p hx).det_pos.ne') n)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem actual_gamma_sym (x : EuclideanFour) (n a b : Fin 4) :
    gammaMatrix (metric p) x n a b=gammaMatrix (metric p) x b a n :=
  MetricTensorCovariantCommutation.christoffel_symmetric p x a n b

theorem actual_coefficient_derivative {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (n i k j l : Fin 4) :
    MetricCurvatureFluxCoefficients.derivative p i k j l n x=
      coefficientVariation (ChartMetricGram.density (metric p) x) ((metric p x)⁻¹)
        (gammaMatrix (metric p) x) n i k j l := by
  have hρ := density_line_hasDerivAt (metric p) (MetricTensorCovariantCommutation.metric_symmetric p)
    (actual_metric_differentiable p hx) (metric_posDef p hx).det_pos n
  have hI (a b : Fin 4) : HasDerivAt (fun s : ℝ =>
      (metric p (x+s • EuclideanSpace.basisFun (Fin 4) ℝ n))⁻¹ a b)
      (inverseVariation ((metric p x)⁻¹) (gammaMatrix (metric p) x) n a b) 0 := by
    have h := line_hasDerivAt (actual_inverse_differentiable p hx a b)
      (EuclideanSpace.basisFun (Fin 4) ℝ n)
    rw [actual_inverse_variation p hx] at h
    exact h
  have hprod := hρ.mul ((hI i j).mul (hI k l))
  simp only [Pi.mul_apply,zero_smul,add_zero] at hprod
  have hc : DifferentiableAt ℝ (MetricCurvatureFluxCoefficients.coefficient p i k j l) x :=
    ((MetricCurvatureFluxCoefficients.smooth p i k j l).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).differentiableAt (by simp)
  have he := (line_hasDerivAt hc (EuclideanSpace.basisFun (Fin 4) ℝ n)).unique hprod
  unfold MetricCurvatureFluxCoefficients.derivative testDerivative
  simpa only [EuclideanSpace.basisFun_apply,coefficientVariation] using he

variable {rank : ℕ}

theorem pointwise_flux_eq_codifferential (A : MatrixConnection rank)
    (F : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (hF : ∀ i k,F x i k= -F x k i) (l : Fin 4) :
    (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
      (MetricCurvatureFluxCoefficients.derivative p i k n l n x • F x i k+
        MetricCurvatureFluxCoefficients.coefficient p i k n l x •
          CoordinateCovariant.derivative A (fun y => F y i k) x n))=
      -(ChartMetricGram.density (metric p) x) •
        (∑ j : Fin 4,(metric p x)⁻¹ j l • codifferential (metric p) A F x j) := by
  have he := algebraicFlux_eq_intrinsic (ChartMetricGram.density (metric p) x)
    ((metric p x)⁻¹) (gammaMatrix (metric p) x) (actual_gamma_sym p x) (F x) hF
      (fun i k n => CoordinateCovariant.derivative A (fun y => F y i k) x n) l
  have ht := intrinsic_trace_reindex (ChartMetricGram.density (metric p) x) ((metric p x)⁻¹)
    (fun i n => by simpa only [star_trivial] using ((metric_posDef p hx).isHermitian.inv).apply n i)
    (fun n i k => tensorDerivative (metric p) A F x n i k) l
  calc
    _ = algebraicFlux (ChartMetricGram.density (metric p) x) ((metric p x)⁻¹)
        (gammaMatrix (metric p) x) (F x)
        (fun i k n => CoordinateCovariant.derivative A (fun y => F y i k) x n) l := by
      simp only [algebraicFlux,actual_coefficient_derivative p hx,MetricCurvatureFluxCoefficients.coefficient]
    _ = ∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
        (ChartMetricGram.density (metric p) x*((metric p x)⁻¹ i n*(metric p x)⁻¹ k l)) •
          tensorDerivative (metric p) A F x n i k := he
    _ = _ := ht

theorem pointwise_curvature_flux_eq_codifferential (A : MatrixConnection rank)
    {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target) (l : Fin 4) :
    (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
      (MetricCurvatureFluxCoefficients.derivative p i k n l n x • curvature A x i k+
        MetricCurvatureFluxCoefficients.coefficient p i k n l x •
          CoordinateCovariant.derivative A (fun y => curvature A y i k) x n))=
      -(ChartMetricGram.density (metric p) x) •
        (∑ j : Fin 4,(metric p x)⁻¹ j l • curvatureCodifferential (metric p) A x j) :=
  pointwise_flux_eq_codifferential p A (fun y i k => curvature A y i k) hx
    (fun i k => CoordinateCurvature.curvature_skew A x k i) l

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The hypotheses identify representatives of the existing L2 classes;
the metric flux/codifferential identity is proved, not supplied. -/
theorem divergenceComponent_eq_codifferential_ae (s : IntrinsicMetricPatch.Patch p)
    (A : MatrixConnection rank) (F : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (hF : ∀ x∈s.U,∀ i k,F x i k= -F x k i)
    (f : MetricCurvatureFlux.Values (rank := rank) s)
    (C : MetricCurvatureFlux.Derivatives (rank := rank) s)
    (hf : ∀ i k,f i k =ᵐ[domainMeasure s.U] fun x => F x i k)
    (hC : ∀ i k,∀ᵐ x ∂domainMeasure s.U,∀ n,
      C i k x n=CoordinateCovariant.derivative A (fun y => F y i k) x n)
    (l : Fin 4) : MetricCurvatureFlux.divergenceComponent s f C l =ᵐ[domainMeasure s.U]
      fun x => -(ChartMetricGram.density (metric p) x) •
        (∑ j : Fin 4,(metric p x)⁻¹ j l • codifferential (metric p) A F x j) := by
  have hf' : ∀ᵐ x ∂domainMeasure s.U,∀ i k,f i k x=F x i k :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => hf i k))
  have hC' : ∀ᵐ x ∂domainMeasure s.U,∀ i k n,
      C i k x n=CoordinateCovariant.derivative A (fun y => F y i k) x n :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => hC i k))
  filter_upwards [MetricCurvatureFlux.divergenceComponent_ae s f C l,
    ae_restrict_mem s.open_patch.measurableSet,hf',hC'] with x hd hx hfx hCx
  calc
    _ = ∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
        (MetricCurvatureFluxCoefficients.derivative p i k n l n x • F x i k+
          MetricCurvatureFluxCoefficients.coefficient p i k n l x •
            CoordinateCovariant.derivative A (fun y => F y i k) x n) := by
      rw [hd]
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [hfx i k,hCx i k n]
    _ = _ := pointwise_flux_eq_codifferential p A F (s.patch_target hx) (hF x hx) l

theorem curvature_divergenceComponent_eq_codifferential_ae (s : IntrinsicMetricPatch.Patch p)
    (A : MatrixConnection rank) (f : MetricCurvatureFlux.Values (rank := rank) s)
    (C : MetricCurvatureFlux.Derivatives (rank := rank) s)
    (hf : ∀ i k,f i k =ᵐ[domainMeasure s.U] fun x => curvature A x i k)
    (hC : ∀ i k,∀ᵐ x ∂domainMeasure s.U,∀ n,
      C i k x n=CoordinateCovariant.derivative A (fun y => curvature A y i k) x n)
    (l : Fin 4) : MetricCurvatureFlux.divergenceComponent s f C l =ᵐ[domainMeasure s.U]
      fun x => -(ChartMetricGram.density (metric p) x) •
        (∑ j : Fin 4,(metric p x)⁻¹ j l • curvatureCodifferential (metric p) A x j) :=
  divergenceComponent_eq_codifferential_ae p s A (fun x i k => curvature A x i k)
    (fun x _hx i k => CoordinateCurvature.curvature_skew A x k i) f C hf hC l

theorem divergence_eq_codifferential_ae (s : IntrinsicMetricPatch.Patch p)
    (A : MatrixConnection rank) (F : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (hF : ∀ x∈s.U,∀ i k,F x i k= -F x k i)
    (f : MetricCurvatureFlux.Values (rank := rank) s)
    (C : MetricCurvatureFlux.Derivatives (rank := rank) s)
    (hf : ∀ i k,f i k =ᵐ[domainMeasure s.U] fun x => F x i k)
    (hC : ∀ i k,∀ᵐ x ∂domainMeasure s.U,∀ n,
      C i k x n=CoordinateCovariant.derivative A (fun y => F y i k) x n) :
    MetricCurvatureFlux.divergence s f C =ᵐ[domainMeasure s.U] fun x =>
      WithLp.toLp 2 (fun l : Fin 4 => -(ChartMetricGram.density (metric p) x) •
        (∑ j : Fin 4,(metric p x)⁻¹ j l • codifferential (metric p) A F x j)) := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure s.U) 2
      (MetricCurvatureFlux.divergenceComponent s f C),
    ae_all_iff.mpr (fun l => divergenceComponent_eq_codifferential_ae p s A F hF f C hf hC l)] with x ha hc
  change MetricCurvatureFlux.divergence s f C x=_ at ha
  rw [ha]
  exact congrArg (WithLp.toLp 2) (funext hc)

end Manifold

end
end YangMillsUniqueness.Geometry.MetricCodifferentialFluxIdentity
