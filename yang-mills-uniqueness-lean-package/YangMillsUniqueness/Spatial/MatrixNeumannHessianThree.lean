import YangMillsUniqueness.Spatial.ScalarNeumannThree
import YangMillsUniqueness.Spatial.MatrixPolynomialThreeDensity
import YangMillsUniqueness.Spatial.ThirdNeumannApproximationSmooth
import YangMillsUniqueness.Spatial.ThirdNeumannOperator

/-!
# A genuine uniform matrix Neumann Hessian estimate in L3

The actual finite orthonormal matrix basis scalarizes all genuine weak
coordinate jets, the ordinary mean and radial Neumann condition. Exact
matrix reconstruction and finite Euclidean assembly transfer the proved
scalar ball estimate to the existing actual smooth matrix Hessian class.
The constant depends on the matrix rank, but not on radius or degree.
-/

namespace YangMillsUniqueness.Spatial.MatrixNeumannHessianThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge
open NewtonFundamentalSolutionDistribution NewtonCompactHessianIdentity
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

abbrev Index (rank : ℕ) := MatrixPolynomialThreeDensity.Index rank
abbrev basis (rank : ℕ) := MatrixPolynomialThreeDensity.basis rank

def scalar (u : Domain → MatrixFiber rank) (k : Index rank) (x : Domain) : ℝ :=
  inner ℝ (basis rank k) (u x)

theorem scalar_contDiff (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (k : Index rank) :
    ContDiff ℝ (⊤ : ℕ∞) (scalar u k) := (innerSL ℝ (basis rank k)).contDiff.comp hu

theorem fderiv_scalar (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (k : Index rank) (x : Domain) :
    fderiv ℝ (scalar u k) x = (innerSL ℝ (basis rank k)).comp (fderiv ℝ u x) :=
  ((innerSL ℝ (basis rank k)).hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv

theorem derivative_scalar (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (k : Index rank) (i : Fin 4) : derivative (scalar u k) i = scalar (coordDeriv u i) k := by
  funext x
  rw [derivative,testDerivative,fderiv_scalar u hu k x]
  simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,scalar,coordDeriv,EuclideanSpace.basisFun_apply]

theorem second_scalar (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (k : Index rank) (i j : Fin 4) (x : Domain) :
    second (scalar u k) i j x = inner ℝ (basis rank k) (coordDeriv (coordDeriv u j) i x) := by
  rw [second,derivative_scalar u hu k j,
    derivative_scalar (coordDeriv u j) (SmoothNeumannHessianEstimate.coordDeriv_smooth hu j) k i]
  rfl

theorem laplacian_scalar (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (k : Index rank) (x : Domain) :
    laplacian (scalar u k) x = inner ℝ (basis rank k) (SmoothNeumannHessianEstimate.laplacian u x) := by
  change (∑ i : Fin 4, second (scalar u k) i i x) =
    inner ℝ (basis rank k) (∑ i : Fin 4, coordDeriv (coordDeriv u i) i x)
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ => second_scalar u hu k i i x

theorem scalar_mean (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hm : (∫ x in ball (0 : Domain) r, u x) = 0) (k : Index rank) :
    (∫ x in ball (0 : Domain) r, scalar u k x) = 0 := by
  have hi : Integrable u (domainMeasure (ball (0 : Domain) r)) :=
    (ThirdNeumannApproximationSmooth.continuous_memLp_three r hu.continuous).integrable (by norm_num)
  have h := (innerSL ℝ (basis rank k)).integral_comp_comm hi
  change (∫ x in ball (0 : Domain) r, scalar u k x) = inner ℝ (basis rank k) (∫ x in ball (0 : Domain) r, u x) at h
  exact h.trans (by rw [hm,inner_zero_right])

theorem scalar_normal (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x, ‖x‖=r → fderiv ℝ u x x=0) (k : Index rank) :
    ∀ x, ‖x‖=r → fderiv ℝ (scalar u k) x x=0 := by
  intro x hx
  rw [fderiv_scalar u hu k x,ContinuousLinearMap.comp_apply,hν x hx,map_zero]

theorem scalar_laplacian_norm_le (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (k : Index rank) (x : Domain) :
    ‖laplacian (scalar u k) x‖ ≤ ‖SmoothNeumannHessianEstimate.laplacian u x‖ := by
  rw [laplacian_scalar u hu k x]
  simpa only [(basis rank).norm_eq_one,one_mul] using
    norm_inner_le_norm (basis rank k) (SmoothNeumannHessianEstimate.laplacian u x)

theorem norm_array_le_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : HilbertArrayLp.Array (Fin 4) V) : ‖a‖ ≤ ∑ i : Fin 4, ‖a i‖ := by
  have he : (∑ i : Fin 4, HilbertArrayLp.single i (a i)) = a := by
    apply PiLp.ext
    intro j
    rw [show (∑ i : Fin 4, HilbertArrayLp.single i (a i)) j =
        ∑ i : Fin 4, (HilbertArrayLp.single i (a i)) j from
      map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) j)
        (fun i : Fin 4 => HilbertArrayLp.single i (a i)) Finset.univ]
    simp only [HilbertArrayLp.single_apply,PiLp.toLp_apply,Pi.single_apply]
    simp
  calc
    _ = ‖∑ i : Fin 4, HilbertArrayLp.single i (a i)‖ := congrArg norm he.symm
    _ ≤ ∑ i : Fin 4, ‖HilbertArrayLp.single i (a i)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => ((HilbertArrayLp.single i).le_opNorm (a i)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (HilbertArrayLp.norm_single_le i) (norm_nonneg (a i)))

def rawHessian (u : Domain → MatrixFiber rank) (x : Domain) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2 (fun i : Fin 4 => coordDeriv (coordDeriv u j) i x))

theorem norm_second_le_sum (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (i j : Fin 4) (x : Domain) :
    ‖coordDeriv (coordDeriv u j) i x‖ ≤ ∑ k : Index rank, ‖second (scalar u k) i j x‖ := by
  calc
    _ = ‖∑ k : Index rank, inner ℝ (basis rank k) (coordDeriv (coordDeriv u j) i x) • basis rank k‖ :=
      congrArg norm ((basis rank).sum_repr' _).symm
    _ ≤ ∑ k : Index rank, ‖inner ℝ (basis rank k) (coordDeriv (coordDeriv u j) i x) • basis rank k‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [norm_smul,(basis rank).norm_eq_one,mul_one,second_scalar u hu k i j x]

theorem norm_rawHessian_le (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Domain) :
    ‖rawHessian u x‖ ≤ 16*(∑ k : Index rank, ‖NewtonCompactHessianThree.hessian (scalar u k) x‖) := by
  have hc (i j : Fin 4) : ‖coordDeriv (coordDeriv u j) i x‖ ≤
      ∑ k : Index rank, ‖NewtonCompactHessianThree.hessian (scalar u k) x‖ := by
    apply (norm_second_le_sum u hu i j x).trans
    apply Finset.sum_le_sum
    intro k _
    exact (PiLp.norm_apply_le (NewtonCompactHessianThree.hessian (scalar u k) x i) j).trans
      (PiLp.norm_apply_le (NewtonCompactHessianThree.hessian (scalar u k) x) i)
  calc
    _ ≤ ∑ j : Fin 4, ‖WithLp.toLp 2 (fun i : Fin 4 => coordDeriv (coordDeriv u j) i x)‖ := norm_array_le_sum _
    _ ≤ ∑ j : Fin 4, ∑ i : Fin 4, ‖coordDeriv (coordDeriv u j) i x‖ :=
      Finset.sum_le_sum fun j _ => norm_array_le_sum _
    _ ≤ ∑ _j : Fin 4, ∑ _i : Fin 4, ∑ k : Index rank, ‖NewtonCompactHessianThree.hessian (scalar u k) x‖ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hc i j
    _ = _ := by simp; ring

theorem continuous_scalarHessian (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (k : Index rank) :
    Continuous (NewtonCompactHessianThree.hessian (scalar u k)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => HilbertArrayLp.Array (Fin 4) ℝ)).comp
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  exact continuous_pi fun j => (smooth_second (scalar_contDiff u hu k) i j).continuous

def constant (rank : ℕ) : ℝ :=
  16*(Module.finrank ℝ (MatrixFiber rank) : ℝ)*ScalarNeumannThree.constant

theorem constant_nonneg (rank : ℕ) : 0 ≤ constant rank := by
  unfold constant
  exact mul_nonneg (by positivity) ScalarNeumannThree.constant_nonneg

theorem scalar_hessian_eLpNorm_le (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hm : (∫ x in ball (0 : Domain) r, u x)=0)
    (hν : ∀ x, ‖x‖=r → fderiv ℝ u x x=0) (k : Index rank) :
    eLpNorm (NewtonCompactHessianThree.hessian (scalar u k)) 3 (domainMeasure (ball (0 : Domain) r)) ≤
      ENNReal.ofReal ScalarNeumannThree.constant*
        eLpNorm (SmoothNeumannHessianEstimate.laplacian u) 3 (domainMeasure (ball (0 : Domain) r)) := by
  have h := ScalarNeumannThree.hessian_eLpNorm_le hr (scalar u k) (scalar_contDiff u hu k)
    (scalar_normal u hu hν k) (scalar_mean u hu hm k)
  exact h.trans (mul_le_mul_right (eLpNorm_mono (smooth_laplacian (scalar_contDiff u hu k)).continuous.aestronglyMeasurable.restrict
    (scalar_laplacian_norm_le u hu k)) _)

theorem hessian_eLpNorm_le (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hm : (∫ x in ball (0 : Domain) r, u x)=0)
    (hν : ∀ x, ‖x‖=r → fderiv ℝ u x x=0) :
    eLpNorm (rawHessian u) 3 (domainMeasure (ball (0 : Domain) r)) ≤
      ENNReal.ofReal (constant rank)*
        eLpNorm (SmoothNeumannHessianEstimate.laplacian u) 3 (domainMeasure (ball (0 : Domain) r)) := by
  let S : Domain → ℝ := ∑ k : Index rank, fun x => ‖NewtonCompactHessianThree.hessian (scalar u k) x‖
  have hS : eLpNorm S 3 (domainMeasure (ball (0 : Domain) r)) ≤
      ∑ k : Index rank, eLpNorm (NewtonCompactHessianThree.hessian (scalar u k)) 3 (domainMeasure (ball (0 : Domain) r)) := by
    have h := eLpNorm_sum_le (s := Finset.univ)
      (f := fun k : Index rank => fun x => ‖NewtonCompactHessianThree.hessian (scalar u k) x‖)
      (μ := domainMeasure (ball (0 : Domain) r)) (by norm_num : (1 : ℝ≥0∞) ≤ 3)
    have he (k : Index rank) :
        eLpNorm (fun x => ‖NewtonCompactHessianThree.hessian (scalar u k) x‖) 3
          (domainMeasure (ball (0 : Domain) r)) =
        eLpNorm (NewtonCompactHessianThree.hessian (scalar u k)) 3
          (domainMeasure (ball (0 : Domain) r)) :=
      eLpNorm_norm _ (continuous_scalarHessian u hu k).aestronglyMeasurable.restrict
    simpa only [S,he] using h
  have hpoint (x : Domain) : ‖rawHessian u x‖ ≤ (16 : ℝ) • S x := by
    simpa only [S,Finset.sum_apply,smul_eq_mul] using norm_rawHessian_le u hu x
  have hconstant : ENNReal.ofReal (constant rank) =
      16*(Fintype.card (Index rank) : ℝ≥0∞)*ENNReal.ofReal ScalarNeumannThree.constant := by
    rw [constant,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num)]
    norm_num [Index,MatrixPolynomialThreeDensity.Index]
  calc
    _ ≤ eLpNorm ((16 : ℝ) • S) 3 (domainMeasure (ball (0 : Domain) r)) :=
      eLpNorm_mono_ae_real
        ((Lp.aestronglyMeasurable (ThirdNeumannApproximationSmooth.smoothHessian (r := r) u hu)).congr
          (ThirdNeumannApproximationSmooth.smoothHessian_ae u hu))
        (Eventually.of_forall hpoint)
    _ = 16*eLpNorm S 3 (domainMeasure (ball (0 : Domain) r)) := by
      rw [eLpNorm_const_smul]
      simp only [← ofReal_norm]
      norm_num
    _ ≤ 16*(∑ k : Index rank, eLpNorm (NewtonCompactHessianThree.hessian (scalar u k)) 3
        (domainMeasure (ball (0 : Domain) r))) := mul_le_mul_right hS _
    _ ≤ 16*(∑ _k : Index rank, ENNReal.ofReal ScalarNeumannThree.constant*
        eLpNorm (SmoothNeumannHessianEstimate.laplacian u) 3 (domainMeasure (ball (0 : Domain) r))) :=
      mul_le_mul_right (Finset.sum_le_sum fun k _ => scalar_hessian_eLpNorm_le hr u hu hm hν k) _
    _ = _ := by rw [hconstant]; simp; ring

theorem smoothHessian_ae_raw (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ThirdNeumannApproximationSmooth.smoothHessian (r := r) u hu =ᵐ[domainMeasure (ball (0 : Domain) r)] rawHessian u :=
  ThirdNeumannApproximationSmooth.smoothHessian_ae u hu

theorem norm_smoothHessian_le (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hm : (∫ x in ball (0 : Domain) r, u x)=0)
    (hν : ∀ x, ‖x‖=r → fderiv ℝ u x x=0) :
    ‖ThirdNeumannApproximationSmooth.smoothHessian (r := r) u hu‖ ≤ constant rank*
      (eLpNorm (SmoothNeumannHessianEstimate.laplacian u) 3 (domainMeasure (ball (0 : Domain) r))).toReal := by
  have hc : Continuous (SmoothNeumannHessianEstimate.laplacian u) := by
    change Continuous (fun x => ∑ i : Fin 4, coordDeriv (coordDeriv u i) i x)
    exact continuous_finsetSum _ fun i _ =>
      (SmoothNeumannHessianEstimate.coordDeriv_smooth (SmoothNeumannHessianEstimate.coordDeriv_smooth hu i) i).continuous
  have hi : eLpNorm (SmoothNeumannHessianEstimate.laplacian u) 3
      (domainMeasure (ball (0 : Domain) r)) ≠ ⊤ :=
    (ThirdNeumannApproximationSmooth.continuous_memLp_three r hc).eLpNorm_ne_top
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi)
    (hessian_eLpNorm_le hr u hu hm hν)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (constant_nonneg rank)] at h
  rw [Lp.norm_def,eLpNorm_congr_ae (smoothHessian_ae_raw u hu)]
  exact h

theorem norm_smoothHessian_le_forcing (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hm : (∫ x in ball (0 : Domain) r, u x)=0)
    (hν : ∀ x, ‖x‖=r → fderiv ℝ u x x=0)
    (f : ThirdNeumannOperator.ForcingValue rank r)
    (hf : f =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => -SmoothNeumannHessianEstimate.laplacian u x) :
    ‖ThirdNeumannApproximationSmooth.smoothHessian (r := r) u hu‖ ≤ constant rank*‖f‖ := by
  have h := norm_smoothHessian_le hr u hu hm hν
  rw [Lp.norm_def f,eLpNorm_congr_ae hf]
  change ‖ThirdNeumannApproximationSmooth.smoothHessian (r := r) u hu‖ ≤ constant rank*
    (eLpNorm (-SmoothNeumannHessianEstimate.laplacian u) 3 (domainMeasure (ball (0 : Domain) r))).toReal
  rw [eLpNorm_neg]
  exact h

theorem radial_normal_of_sum (u : Domain → MatrixFiber rank)
    (hν : ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv u i x)=0) :
    ∀ x, ‖x‖=r → fderiv ℝ u x x=0 := by
  intro x hx
  have he : x = ∑ i : Fin 4, x i • EuclideanSpace.basisFun (Fin 4) ℝ i :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x |>.symm
  have h := hν x (by simpa only [mem_sphere,dist_zero_right] using hx)
  calc
    _ = fderiv ℝ u x (∑ i : Fin 4, x i • EuclideanSpace.basisFun (Fin 4) ℝ i) := congrArg (fderiv ℝ u x) he
    _ = ∑ i : Fin 4, x i • coordDeriv u i x := by rw [map_sum]; simp only [map_smul,coordDeriv]
    _ = 0 := by simpa only [sub_zero] using h

theorem norm_smoothHessian_le_forcing_sum (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hm : (∫ x in ball (0 : Domain) r, u x)=0)
    (hν : ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv u i x)=0)
    (f : ThirdNeumannOperator.ForcingValue rank r)
    (hf : f =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => -SmoothNeumannHessianEstimate.laplacian u x) :
    ‖ThirdNeumannApproximationSmooth.smoothHessian (r := r) u hu‖ ≤ constant rank*‖f‖ :=
  norm_smoothHessian_le_forcing hr u hu hm (radial_normal_of_sum u hν) f hf

end
end YangMillsUniqueness.Spatial.MatrixNeumannHessianThree
