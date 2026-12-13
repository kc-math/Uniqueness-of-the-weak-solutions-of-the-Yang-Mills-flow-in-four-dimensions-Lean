import YangMillsUniqueness.Geometry.GeometricRelativeDerivativeNativeTransport
import YangMillsUniqueness.Geometry.GeometricPhysicalH1Recovery

/-! Localized inverse recovery of actual relative covariant derivatives.
The scalar localization is applied to the algebraic inverse assembly,
retaining inverse Hessian and connection transformation terms. -/
namespace YangMillsUniqueness.Spatial.RelativeCutoffInverseRecovery
noncomputable section
open MeasureTheory Geometry Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients SmoothChartTwoFormCoefficients
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (x : Domain) (s : ℝ) : IsFiniteMeasure (domainMeasure (ball x s)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem relation_of_covariant {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
    (hU : IsOpen U) (A : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (qfour : Lp (MatrixFiber rank) 4 (domainMeasure U)) (hq : qfour =ᵐ[domainMeasure U] q)
    (D C : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : WeakGradient U q D)
    (hc : WeakCovariantGauge.HasCovariantGradient U A q C) :
    C =ᵐ[domainMeasure U] fun x => D x+WeakNeumannSolver.coefficientBracket (A x) (q x) := by
  let B := WeakNeumannSolver.bracketL (domainMeasure U) A qfour
  have hnew : WeakCovariantGauge.HasCovariantGradient U A q
      (D+B : Lp (CoefficientFiber rank) 2 (domainMeasure U)) := by
    apply SmoothWeakGradient.weakGradient_congr hw (EventuallyEq.refl _ _)
    filter_upwards [Lp.coeFn_add D B,WeakNeumannSolver.bracketL_ae (domainMeasure U) A qfour,hq] with x ha hb hq
    rw [ha]
    change D x=D x+B x-WeakNeumannSolver.coefficientBracket (A x) (q x)
    rw [show B x=_ from hb,hq,add_sub_cancel_right]
  have he := Geometry.GeometricRelativeDerivativeNativeTransport.covariant_unique hU A q C (D+B) hc hnew
  filter_upwards [Lp.coeFn_add D B,WeakNeumannSolver.bracketL_ae (domainMeasure U) A qfour,hq] with x ha hb hq
  exact (congrArg (fun Z : Lp (CoefficientFiber rank) 2 (domainMeasure U) => Z x) he).trans
    (ha.trans (congrArg (fun Z : CoefficientFiber rank => D x+Z) (hb.trans (congrArg
      (WeakNeumannSolver.coefficientBracket (A x)) hq))))

def covector {rank : ℕ} (A : CoefficientFiber rank) : Domain →ₗ[ℝ] MatrixFiber rank where
  toFun v := ∑ k : Fin 4,v k • A k
  map_add' v z := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' s v := by simp only [PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem covector_action {rank : ℕ} (L : Domain →L[ℝ] Domain) (A : CoefficientFiber rank) (v : Domain) :
    covector (NonlinearChartDifferential.action L A) v=covector A (L v) := by
  calc
    _ = ∑ k : Fin 4,v k • covector A (L (EuclideanSpace.single k 1)) := rfl
    _ = covector A (∑ k : Fin 4,v k • L (EuclideanSpace.single k 1)) := by rw [map_sum];simp only [map_smul]
    _ = _ := congrArg (covector A) (TwoTensorLinearPullback.map_eq_sum L v).symm

theorem inverse_connection_action {rank : ℕ} (L M : Domain →L[ℝ] Domain)
    (hLM : L.comp M=ContinuousLinearMap.id ℝ Domain) (A : CoefficientFiber rank) :
    NonlinearChartDifferential.action M (NonlinearChartDifferential.action L A)=A := by
  apply PiLp.ext
  intro k
  change covector (NonlinearChartDifferential.action L A) (M (EuclideanSpace.single k 1))=A k
  rw [covector_action]
  have hv : L (M (EuclideanSpace.single k 1))=EuclideanSpace.single k 1 :=
    congrArg (fun F : Domain →L[ℝ] Domain => F (EuclideanSpace.single k 1)) hLM
  rw [hv]
  simp [covector,PiLp.single_apply]

variable {rank : ℕ} (w : Window2)
  (hInv : ContDiffOn ℝ (⊤ : ℕ∞) (w).chart.symm (w).chart.target)
local notation "v" => TwoFormCutoffInverseRecovery.inverseWindow w hInv

theorem inverse_measure : (v).toWindow.targetMeasure≤(w).sourceMeasure := by
  have he := InverseC2ChartWindow.inverse_image w
    (hInv.of_le (WithTop.coe_le_coe.mpr le_top))
  have hv : (v).toWindow.image=(w).U := he
  exact Measure.restrict_mono_set volume hv.le

def valuePull : Lp (MatrixFiber rank) 2 (w).sourceMeasure →L[ℝ] Lp (MatrixFiber rank) 2 (v).sourceMeasure :=
  NonlinearChartRestriction.pullFrom (v).toWindow (inverse_measure w hInv) 2 (by norm_num)
def derivativePull : Lp (CoefficientFiber rank) 2 (w).sourceMeasure →L[ℝ] Lp (CoefficientFiber rank) 2 (v).sourceMeasure :=
  NonlinearChartDifferential.pullL (v).toWindow (inverse_measure w hInv) 2 (by norm_num)

include hInv in
theorem inverse_connection_ae (a : Domain → CoefficientFiber rank)
    (A : Domain → CoefficientFiber rank)
    (hA : A =ᵐ[(w).sourceMeasure] Geometry.GeometricRelativeDerivativeNativeTransport.pulledConnection w a) :
    Geometry.GeometricRelativeDerivativeNativeTransport.pulledConnection v A =ᵐ[(v).sourceMeasure] a := by
  have hp := (w).toWindow.quasi_inverse.ae hA
  filter_upwards [hp,ae_restrict_mem (w).toWindow.image_open.measurableSet] with x hA hx
  change NonlinearChartDifferential.action (fderiv ℝ (w).chart.symm x) (A (NonlinearChartMeasure.point (w).chart.symm x))=a x
  rw [hA]
  change NonlinearChartDifferential.action (fderiv ℝ (w).chart.symm x)
    (NonlinearChartDifferential.action (fderiv ℝ (w).chart (NonlinearChartMeasure.point (w).chart.symm x))
      (a (NonlinearChartMeasure.point (w).chart (NonlinearChartMeasure.point (w).chart.symm x))))=a x
  rw [(w).toWindow.point_right_inv hx]
  have hxt : x∈(w).chart.target := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact (w).chart.map_source (w.patch_source hy)
  have hd : (fderiv ℝ (w).chart (NonlinearChartMeasure.point (w).chart.symm x)).comp
      (fderiv ℝ (w).chart.symm x)=ContinuousLinearMap.id ℝ Domain := by
    rw [NonlinearChartMeasure.point_eq _ hxt]
    exact (v).toWindow.inverse_derivative hxt
  exact inverse_connection_action _ _ hd _

abbrev Pair := Fin 4×Fin 4
abbrev Values (rank : ℕ) (w : Window2) := Pair → Lp (MatrixFiber rank) 2 (w).sourceMeasure
abbrev Gradients (rank : ℕ) (w : Window2) := Pair → Lp (CoefficientFiber rank) 2 (w).sourceMeasure

def assembly (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4) :
    Lp (CoefficientFiber rank) 2 (v).sourceMeasure :=
  ∑ z : Pair,CompactScalarGradient.gradient (v).toWindow (coefficient v i k z.1 z.2)
    (coefficient_smooth v hInv i k z.1 z.2)
    (valuePull w hInv (Q z)) (derivativePull w hInv (C z))

theorem assembly_ae (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4) :
    assembly w hInv Q C i k =ᵐ[(v).sourceMeasure] fun x => WithLp.toLp 2 (fun j : Fin 4 =>
      ∑ z : Pair,(testDerivative (coefficient v i k z.1 z.2) x j • Q z (NonlinearChartMeasure.point (w).chart.symm x)+
        coefficient v i k z.1 z.2 x • NonlinearChartDifferential.action (fderiv ℝ (w).chart.symm x)
          (C z (NonlinearChartMeasure.point (w).chart.symm x)) j)) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (v).sourceMeasure 2 Finset.univ
      (fun z : Pair => CompactScalarGradient.gradient (v).toWindow (coefficient v i k z.1 z.2)
        (coefficient_smooth v hInv i k z.1 z.2) (valuePull w hInv (Q z)) (derivativePull w hInv (C z))),
    ae_all_iff.mpr (fun z : Pair => CompactScalarGradient.gradient_ae (v).toWindow (coefficient v i k z.1 z.2)
      (coefficient_smooth v hInv i k z.1 z.2) (valuePull w hInv (Q z)) (derivativePull w hInv (C z))),
    ae_all_iff.mpr (fun z : Pair => NonlinearChartRestriction.pullFrom_ae (v).toWindow (inverse_measure w hInv)
      2 (by norm_num) (Q z)),
    ae_all_iff.mpr (fun z : Pair => NonlinearChartDifferential.pullL_ae (v).toWindow (inverse_measure w hInv)
      2 (by norm_num) (C z))] with x hs hg hq hc
  rw [show assembly w hInv Q C i k x=_ from hs]
  apply PiLp.ext
  intro j
  have he := map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j)
    (fun z : Pair => CompactScalarGradient.gradient (v).toWindow (coefficient v i k z.1 z.2)
      (coefficient_smooth v hInv i k z.1 z.2) (valuePull w hInv (Q z)) (derivativePull w hInv (C z)) x) Finset.univ
  apply he.trans
  change _ = ∑ z : Pair,(testDerivative (coefficient v i k z.1 z.2) x j • Q z (NonlinearChartMeasure.point (w).chart.symm x)+
    coefficient v i k z.1 z.2 x • NonlinearChartDifferential.action (fderiv ℝ (w).chart.symm x)
      (C z (NonlinearChartMeasure.point (w).chart.symm x)) j)
  apply Finset.sum_congr rfl
  intro z _
  rw [hg z]
  exact congrArg₂ (fun (q : MatrixFiber rank) (D : CoefficientFiber rank) =>
    testDerivative (coefficient v i k z.1 z.2) x j • q+coefficient v i k z.1 z.2 x • D j) (hq z) (hc z)

include hInv in
theorem inverse_values_ae (Q : Values rank w) (F : Domain → TensorFiber rank)
    (hQ : ∀ z : Pair,Q z =ᵐ[(w).sourceMeasure] fun y =>
      principal (jacobian w y) (F (NonlinearChartMeasure.point (w).chart y)) z.1 z.2) (i k : Fin 4) :
    ((∑ z : Pair,CompactScalarGradient.multiply (v).toWindow (coefficient v i k z.1 z.2)
      (coefficient_smooth v hInv i k z.1 z.2).continuousOn 2 (valuePull w hInv (Q z))) :
      Lp (MatrixFiber rank) 2 (v).sourceMeasure) =ᵐ[(v).sourceMeasure]
      fun x => F x i k := by
  have hback := (w).toWindow.quasi_inverse.ae (ae_all_iff.mpr hQ)
  filter_upwards [HilbertArrayLp.lp_sum_ae (v).sourceMeasure 2 Finset.univ
      (fun z : Pair => CompactScalarGradient.multiply (v).toWindow (coefficient v i k z.1 z.2)
        (coefficient_smooth v hInv i k z.1 z.2).continuousOn 2 (valuePull w hInv (Q z))),
    ae_all_iff.mpr (fun z : Pair => CompactScalarGradient.multiply_ae (v).toWindow (coefficient v i k z.1 z.2)
      (coefficient_smooth v hInv i k z.1 z.2).continuousOn 2 (valuePull w hInv (Q z))),
    ae_all_iff.mpr (fun z : Pair => NonlinearChartRestriction.pullFrom_ae (v).toWindow (inverse_measure w hInv)
      2 (by norm_num) (Q z)),hback,ae_restrict_mem (w).toWindow.image_open.measurableSet] with x hs hm hp hQ hx
  rw [hs]
  have he : (∑ z : Pair,coefficient v i k z.1 z.2 x • Q z (NonlinearChartMeasure.point (w).chart.symm x))=
      principal (jacobian v x) (principal (jacobian w (NonlinearChartMeasure.point (w).chart.symm x)) (F x)) i k := by
    rw [principal_apply]
    simp only [Fintype.sum_prod_type,coefficient]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hQ (a,b),(w).toWindow.point_right_inv hx]
  calc
    _ = ∑ z : Pair,coefficient v i k z.1 z.2 x • Q z (NonlinearChartMeasure.point (w).chart.symm x) :=
      Finset.sum_congr rfl (fun z _ => (hm z).trans (congrArg (fun q : MatrixFiber rank =>
        coefficient v i k z.1 z.2 x • q) (hp z)))
    _ = _ := he
    _ = _ := congrArg (fun T : TensorFiber rank => T i k) (TwoFormCutoffInverseRecovery.inverse_principal w hInv hx (F x))

variable {ψ : Domain → ℝ} (hψ : ContinuousOn ψ (w).chart.source)

def weightedValues (Q : Values rank w) : Values rank w :=
  fun z => CompactScalarGradient.multiply (w).toWindow ψ hψ 2 (Q z)
def weightedGradients (C : Gradients rank w) : Gradients rank w :=
  fun z => CompactScalarGradient.multiply (w).toWindow ψ hψ 2 (C z)

theorem weighted_assembly_ae (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4) :
    assembly w hInv (weightedValues w hψ Q) (weightedGradients w hψ C) i k =ᵐ[(v).sourceMeasure]
      fun x => ψ (NonlinearChartMeasure.point (w).chart.symm x) • assembly w hInv Q C i k x := by
  have hq := (NonlinearChartRestriction.quasiFrom (v).toWindow (inverse_measure w hInv)).ae
    (ae_all_iff.mpr (fun z : Pair => CompactScalarGradient.multiply_ae (w).toWindow ψ hψ 2 (Q z)))
  have hc := (NonlinearChartRestriction.quasiFrom (v).toWindow (inverse_measure w hInv)).ae
    (ae_all_iff.mpr (fun z : Pair => CompactScalarGradient.multiply_ae (w).toWindow ψ hψ 2 (C z)))
  filter_upwards [assembly_ae w hInv (weightedValues w hψ Q) (weightedGradients w hψ C) i k,
    assembly_ae w hInv Q C i k,hq,hc] with x hw hu hq hc
  rw [hw,hu]
  apply PiLp.ext
  intro j
  simp only [PiLp.toLp_apply,PiLp.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hq' : weightedValues w hψ Q z (NonlinearChartMeasure.point (w).chart.symm x)=
      ψ (NonlinearChartMeasure.point (w).chart.symm x) • Q z (NonlinearChartMeasure.point (w).chart.symm x) := hq z
  have hc' : weightedGradients w hψ C z (NonlinearChartMeasure.point (w).chart.symm x)=
      ψ (NonlinearChartMeasure.point (w).chart.symm x) • C z (NonlinearChartMeasure.point (w).chart.symm x) := hc z
  rw [hq',hc']
  have ha := congrArg (fun D : CoefficientFiber rank => D j)
    (map_smul (NonlinearChartDifferential.actionL (fderiv ℝ (w).chart.symm x))
      (ψ (NonlinearChartMeasure.point (w).chart.symm x)) (C z (NonlinearChartMeasure.point (w).chart.symm x)))
  change NonlinearChartDifferential.action (fderiv ℝ (w).chart.symm x)
    (ψ (NonlinearChartMeasure.point (w).chart.symm x) • C z (NonlinearChartMeasure.point (w).chart.symm x)) j=
      ψ (NonlinearChartMeasure.point (w).chart.symm x) •
        NonlinearChartDifferential.action (fderiv ℝ (w).chart.symm x) (C z (NonlinearChartMeasure.point (w).chart.symm x)) j at ha
  rw [ha]
  simp only [smul_add,smul_smul]
  congr 1 <;> rw [mul_comm]

variable {b a : Domain} (η : ContDiffBump b) (φ : ContDiffBump a)

def recover (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4) :
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  LpZeroExtensionLinear.map volume (w).toWindow.image (w).toWindow.image_open.measurableSet 2
    (CompactScalarGradient.multiply (v).toWindow η η.continuous.continuousOn 2 (assembly w hInv Q C i k))

theorem recover_ae (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4)
    (R : Domain → CoefficientFiber rank) (hR : assembly w hInv Q C i k =ᵐ[(v).sourceMeasure] R) :
    recover w hInv η Q C i k =ᵐ[volume] (w).toWindow.image.indicator (fun x => η x • R x) := by
  have hloc : CompactScalarGradient.multiply (v).toWindow η η.continuous.continuousOn 2
      (assembly w hInv Q C i k) =ᵐ[(v).sourceMeasure] fun x => η x • R x := by
    filter_upwards [CompactScalarGradient.multiply_ae (v).toWindow η η.continuous.continuousOn 2
      (assembly w hInv Q C i k),hR] with x hm hr
    exact hm.trans (congrArg (fun D : CoefficientFiber rank => η x • D) hr)
  have hm := (ae_restrict_iff' (w).toWindow.image_open.measurableSet).mp hloc
  filter_upwards [LpZeroExtensionLinear.map_ae volume (w).toWindow.image (w).toWindow.image_open.measurableSet 2
    (CompactScalarGradient.multiply (v).toWindow η η.continuous.continuousOn 2 (assembly w hInv Q C i k)),hm] with x he hm
  rw [show recover w hInv η Q C i k x=_ from he]
  by_cases hx : x∈(w).toWindow.image
  · rw [indicator_of_mem hx _,indicator_of_mem hx _]
    exact hm hx
  · simp only [indicator_of_notMem hx]

include hψ in
theorem recover_weighted_ae (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4)
    (R : Domain → CoefficientFiber rank) (hR : assembly w hInv Q C i k =ᵐ[(v).sourceMeasure] R)
    (hφ : tsupport φ⊆(w).toWindow.image) (hscalar : ∀ y∈(w).U,ψ y=φ ((w).chart y))
    (hηφ : ∀ x,φ x*η x=φ x) :
    recover w hInv η (weightedValues w hψ Q) (weightedGradients w hψ C) i k =ᵐ[volume]
      fun x => φ x • R x := by
  have hw : assembly w hInv (weightedValues w hψ Q) (weightedGradients w hψ C) i k =ᵐ[(v).sourceMeasure]
      fun x => ψ (NonlinearChartMeasure.point (w).chart.symm x) • R x := by
    filter_upwards [weighted_assembly_ae w hInv hψ Q C i k,hR] with x hw hr
    exact hw.trans (congrArg (fun D : CoefficientFiber rank => ψ (NonlinearChartMeasure.point (w).chart.symm x) • D) hr)
  filter_upwards [recover_ae w hInv η (weightedValues w hψ Q) (weightedGradients w hψ C) i k _ hw] with x hx
  rw [hx]
  by_cases hy : x∈(w).toWindow.image
  · have hs : ψ (NonlinearChartMeasure.point (w).chart.symm x)=φ x := by
      obtain ⟨y,hy,rfl⟩ := hy
      rw [NonlinearChartMeasure.point_eq _ ((w).chart.map_source (w.patch_source hy)),(w).chart.left_inv (w.patch_source hy)]
      exact hscalar y hy
    rw [indicator_of_mem hy _,hs,smul_smul,mul_comm (η x),hηφ x]
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hφ ht))
    simp only [indicator_of_notMem hy,hz,zero_smul]

end
end YangMillsUniqueness.Spatial.RelativeCutoffInverseRecovery

namespace YangMillsUniqueness.Spatial.RelativeCutoffInverseBounds
noncomputable section
open MeasureTheory Geometry RelativeCutoffInverseRecovery
open scoped ENNReal BigOperators ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
theorem weighted_square {J : Type*} [Fintype J] (a b q c : J → ℝ) {x : ℝ}
    (hx : 0≤x) (h : x≤∑ j,(a j*q j+b j*c j)) :
    x^2≤2*(∑ j,(a j)^2)*(∑ j,(q j)^2)+2*(∑ j,(b j)^2)*(∑ j,(c j)^2) := by
  have hs := pow_le_pow_left₀ hx h 2
  simp only [Finset.sum_add_distrib] at hs
  have ha := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a q
  have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b c
  nlinarith only [hs,ha,hb,sq_nonneg ((∑ j,a j*q j)-(∑ j,b j*c j))]

variable {rank : ℕ} (w : C2ChartCoefficients.Window2)
  (hi : ContDiffOn ℝ (⊤ : ℕ∞) w.chart.symm w.chart.target)
local notation "v" => TwoFormCutoffInverseRecovery.inverseWindow w hi
def valueSquares (i k : Fin 4) : ℝ := 8*∑ z : Pair,∑ j : Fin 4,
  (Geometry.GeometricRelativeDerivativeNativeTransport.valueCoefficient (rank := rank) v i k z.1 z.2 j)^2
def relativeSquares (i k : Fin 4) : ℝ := 8*∑ z : Pair,∑ _j : Fin 4,
  (Geometry.GeometricRelativeDerivativeNativeTransport.relativeCoefficient (rank := rank) v i k z.1 z.2)^2
def constant (i k : Fin 4) : ℝ := 1+valueSquares (rank := rank) w hi i k+relativeSquares (rank := rank) w hi i k
theorem valueSquares_nonneg (i k : Fin 4) : 0≤valueSquares (rank := rank) w hi i k := by
  unfold valueSquares
  positivity
theorem relativeSquares_nonneg (i k : Fin 4) : 0≤relativeSquares (rank := rank) w hi i k := by
  unfold relativeSquares
  positivity
theorem constant_pos (i k : Fin 4) : 0<constant (rank := rank) w hi i k := by
  have hq := valueSquares_nonneg (rank := rank) w hi i k
  have hc := relativeSquares_nonneg (rank := rank) w hi i k
  unfold constant
  linarith
end
end YangMillsUniqueness.Spatial.RelativeCutoffInverseBounds

namespace YangMillsUniqueness.Geometry.NormalizedRelativeCutoffInverseRecovery
noncomputable section
open Bundle Manifold MeasureTheory Geometry Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients RelativeCutoffInverseRecovery ManifoldTangentMetric
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (x : Domain) (s : ℝ) : IsFiniteMeasure (domainMeasure (ball x s)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (P : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (hO : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hP : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (B t))
  (hr : 0<r) (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "hs" => NormalizedChartTransitionWindow.window_smooth d
local notation "hImage" => NormalizedChartTransitionWindow.window_image d
local notation "hi" => NormalizedChartTransitionWindow.inverse_smooth p q
local notation "v" => TwoFormCutoffInverseRecovery.inverseWindow w hi
local notation "Nq" => GeometricRelativeDerivativeNativeTransport.nativeValue O P
local notation "NR" => GeometricRelativeDerivativeNativeTransport.nativeRelative O P hO hP hr
local instance finite_window : IsFiniteMeasure (domainMeasure (w).U) := (w).toWindow.source_finite
local instance finite_image : IsFiniteMeasure (domainMeasure (w).toWindow.image) := (v).toWindow.source_finite

def commonValue (t : ℝ) : RelativeCutoffInverseRecovery.Values rank w :=
  fun z => SmoothChartTwoFormH1.values w hs hImage 2 (by norm_num) (Nq t) z.1 z.2
def commonOrdinary (t : ℝ) : RelativeCutoffInverseRecovery.Gradients rank w :=
  fun z => SmoothChartTwoFormH1.derivatives w hs hImage (Nq t)
    (fun a c => ConstructedCovariantCurvatureDifference.ordinary O P hO hP hr a c t) z.1 z.2
def commonRelative (t : ℝ) : RelativeCutoffInverseRecovery.Gradients rank w :=
  fun z => GeometricRelativeDerivativeNativeTransport.transport O P hO hP hr w hs hImage t z.1 z.2
def connection (t : ℝ) : Lp (CoefficientFiber rank) 4 (w).sourceMeasure :=
  ConstructedCurvatureChartCovariant.connectionFour O w hImage t
local notation "Q" => commonValue O P d
local notation "D" => commonOrdinary O P hO hP hr d
local notation "C" => commonRelative O P hO hP hr d
local notation "Aχ" => connection O d

theorem common_weak (t : ℝ) (z : RelativeCutoffInverseRecovery.Pair) :
    WeakGradient (w).U (Q t z) (D t z) :=
  SmoothChartTwoFormH1.weakGradient w hs hImage hr _ _
    (fun a c => ConstructedCovariantCurvatureDifference.ordinary_weak O P hO hP hr a c t) z.1 z.2

theorem common_relation (t : ℝ) (z : RelativeCutoffInverseRecovery.Pair) :
    C t z =ᵐ[(w).sourceMeasure] fun x => D t z x+WeakNeumannSolver.coefficientBracket (Aχ t x) (Q t z x) := by
  let Qfour : Lp (MatrixFiber rank) 4 (w).sourceMeasure := WeakBallCritical.valueFour (0 : Domain) d.positive
    (Q t z) (D t z) (common_weak O P hO hP hr d t z)
  exact RelativeCutoffInverseRecovery.relation_of_covariant (w).open_patch (Aχ t) (Q t z) Qfour
    (WeakBallCritical.valueFour_ae (0 : Domain) d.positive _ _ _) (D t z) (C t z)
    (common_weak O P hO hP hr d t z)
    (GeometricRelativeDerivativeNativeTransport.transport_covariant O P hO hP hr w hs hImage t z.1 z.2)

set_option linter.defProp false in
def backImage : (v).toWindow.image⊆ball (0 : Domain) d.radius :=
  (InverseC2ChartWindow.inverse_image w ((hi).of_le (WithTop.coe_le_coe.mpr le_top))).le

theorem back_covariant (t : ℝ) (i k : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (v).U
      (GeometricRelativeDerivativeNativeTransport.pulledConnection v (Aχ t))
      (SmoothChartTwoFormH1.values v hi (backImage d) 2 (by norm_num) (fun a c => Q t (a,c)) i k)
      (RelativeCutoffInverseRecovery.assembly w hi (Q t) (C t) i k) :=
  GeometricRelativeDerivativeNativeTransport.transport_covariantGradient v hi (backImage d) d.positive
    (Aχ t) (fun a c => Q t (a,c)) (fun a c => D t (a,c)) (fun a c => C t (a,c))
    (fun a c => common_weak O P hO hP hr d t (a,c))
    (fun a c => common_relation O P hO hP hr d t (a,c)) i k

def nativeTensor (t : ℝ) : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)) :=
  SmoothChartTwoFormCompatibility.tensor (ball b r) 2 (Nq t)

theorem common_value_ae (t : ℝ) (z : RelativeCutoffInverseRecovery.Pair) :
    Q t z =ᵐ[(w).sourceMeasure] fun x => principal (jacobian w x)
      (nativeTensor O P t (NonlinearChartMeasure.point (w).chart x)) z.1 z.2 := by
  have he := SmoothChartTwoFormCompatibility.tensor_values_eq w hs hImage 2 (by norm_num) (Nq t)
  filter_upwards [SmoothChartTwoFormCompatibility.tensor_ae (w).U 2
      (SmoothChartTwoFormH1.values w hs hImage 2 (by norm_num) (Nq t)),
    CompactChartOperator.pullL_ae (w).toWindow (principalField w) (principalField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le (w).toWindow hImage) 2 (by norm_num) (nativeTensor O P t)] with x hv hp
  exact (hv z.1 z.2).symm.trans ((congrArg (fun Z : Lp (TensorFiber rank) 2 (w).sourceMeasure => Z x z.1 z.2) he).trans
    (congrArg (fun Z : TensorFiber rank => Z z.1 z.2) hp))

theorem back_value_ae (t : ℝ) (i k : Fin 4) :
    SmoothChartTwoFormH1.values v hi (backImage d) 2 (by norm_num) (fun a c => Q t (a,c)) i k =ᵐ[(v).sourceMeasure]
      Nq t i k := by
  filter_upwards [RelativeCutoffInverseRecovery.inverse_values_ae w hi (Q t) (nativeTensor O P t)
      (common_value_ae O P d t) i k,
    ae_mono (NonlinearChartSobolev.image_measure_le (w).toWindow hImage)
      (SmoothChartTwoFormCompatibility.tensor_ae (ball b r) 2 (Nq t))] with x hv hn
  exact hv.trans (hn i k)

def nativeRestriction (t : ℝ) (i k : Fin 4) : Lp (CoefficientFiber rank) 2 (v).sourceMeasure :=
  NonlinearChartRestriction.restrictL (NonlinearChartSobolev.image_measure_le (w).toWindow hImage) 2 (NR t i k)

theorem assembly_native_ae (t : ℝ) (i k : Fin 4) :
    RelativeCutoffInverseRecovery.assembly w hi (Q t) (C t) i k =ᵐ[(v).sourceMeasure] NR t i k := by
  have hback := (back_covariant O P hO hP hr d t i k).congr
    (RelativeCutoffInverseRecovery.inverse_connection_ae w hi
      (O.node (projIcc 0 T hT.le t)).connection.four (Aχ t)
      (GeometricRelativeDerivativeNativeTransport.source_connection_ae O w hImage t))
    (back_value_ae O P d t i k) (EventuallyEq.refl _ _)
  have hnraw : WeakCovariantGauge.HasCovariantGradient (w).toWindow.image
      (O.node (projIcc 0 T hT.le t)).connection.four (Nq t i k) (NR t i k) :=
    WeakGradientOpenLocalization.restrict
      (ConstructedCovariantCurvatureDifference.relative_has_covariantGradient O P hO hP hr i k t) hImage
  have hn : WeakCovariantGauge.HasCovariantGradient (w).toWindow.image
      (O.node (projIcc 0 T hT.le t)).connection.four (Nq t i k) (nativeRestriction O P hO hP hr d t i k) :=
    hnraw.congr
      (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
      (NonlinearChartRestriction.restrictL_ae (NonlinearChartSobolev.image_measure_le (w).toWindow hImage)
        2 (NR t i k)).symm
  have he := GeometricRelativeDerivativeNativeTransport.covariant_unique (w).toWindow.image_open
    (O.node (projIcc 0 T hT.le t)).connection.four (Nq t i k)
    (RelativeCutoffInverseRecovery.assembly w hi (Q t) (C t) i k) (nativeRestriction O P hO hP hr d t i k) hback hn
  have heAE : RelativeCutoffInverseRecovery.assembly w hi (Q t) (C t) i k =ᵐ[(v).sourceMeasure]
      nativeRestriction O P hO hP hr d t i k :=
    Eventually.of_forall (fun x => congrArg (fun Z : Lp (CoefficientFiber rank) 2 (v).sourceMeasure => Z x) he)
  exact heAE.trans
    (NonlinearChartRestriction.restrictL_ae (NonlinearChartSobolev.image_measure_le (w).toWindow hImage) 2 (NR t i k))

end
end YangMillsUniqueness.Geometry.NormalizedRelativeCutoffInverseRecovery

namespace YangMillsUniqueness.Spatial.RelativeCutoffInverseRecovery
noncomputable section
open MeasureTheory Geometry Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients SmoothChartTwoFormCoefficients
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (w : Window2) (hInv : ContDiffOn ℝ (⊤ : ℕ∞) (w).chart.symm (w).chart.target)
local notation "v" => TwoFormCutoffInverseRecovery.inverseWindow w hInv

theorem norm_assembly_le (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4) :
    ‖assembly w hInv Q C i k‖≤∑ z : Pair,∑ j : Fin 4,
      (Geometry.GeometricRelativeDerivativeNativeTransport.valueCoefficient (rank := rank) v i k z.1 z.2 j*‖Q z‖+
        Geometry.GeometricRelativeDerivativeNativeTransport.relativeCoefficient (rank := rank) v i k z.1 z.2*‖C z‖) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  apply (CompactScalarGradient.norm_gradient_le (v).toWindow (coefficient v i k z.1 z.2)
    (coefficient_smooth v hInv i k z.1 z.2) (valuePull w hInv (Q z)) (derivativePull w hInv (C z))).trans
  apply Finset.sum_le_sum
  intro j _
  have hq := mul_le_mul_of_nonneg_left
    (NonlinearChartRestriction.norm_pullFrom_le (v).toWindow (inverse_measure w hInv) 2 (by norm_num) (Q z))
    (CompactScalarGradient.bound_nonneg (V := MatrixFiber rank) (v).toWindow
      (fun x => testDerivative (coefficient v i k z.1 z.2) x j))
  have hC := (Geometry.GeometricRelativeDerivativeNativeTransport.norm_project_le v j (derivativePull w hInv (C z))).trans
    (NonlinearChartDifferential.norm_pullL_le (v).toWindow (inverse_measure w hInv) 2 (by norm_num) (C z))
  have hc := mul_le_mul_of_nonneg_left hC
    (CompactScalarGradient.bound_nonneg (V := MatrixFiber rank) (v).toWindow (coefficient v i k z.1 z.2))
  exact (add_le_add hq hc).trans_eq (by
    dsimp only [Geometry.GeometricRelativeDerivativeNativeTransport.valueCoefficient,
      Geometry.GeometricRelativeDerivativeNativeTransport.relativeCoefficient]
    ring)

theorem norm_recover_le {b : Domain} (η : ContDiffBump b) (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4) :
    ‖recover w hInv η Q C i k‖≤∑ z : Pair,∑ j : Fin 4,
      (Geometry.GeometricRelativeDerivativeNativeTransport.valueCoefficient (rank := rank) v i k z.1 z.2 j*‖Q z‖+
        Geometry.GeometricRelativeDerivativeNativeTransport.relativeCoefficient (rank := rank) v i k z.1 z.2*‖C z‖) := by
  have hn : ‖recover w hInv η Q C i k‖≤‖assembly w hInv Q C i k‖ := by
    rw [recover,LpZeroExtensionLinear.norm_map]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [CompactScalarGradient.multiply_ae (v).toWindow η η.continuous.continuousOn 2
      (assembly w hInv Q C i k)] with x hx
    rw [hx,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_of_nonneg η.nonneg];exact η.le_one)
  exact hn.trans (norm_assembly_le w hInv Q C i k)

theorem native_cutoff_ae {b a : Domain} {r : ℝ} (φ : ContDiffBump a) (hφ : tsupport φ⊆ball b r)
    (R : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2
      (SmoothBallMultiplier.multiply b r φ φ.continuous R) =ᵐ[volume] fun x => φ x • R x := by
  have hm := (ae_restrict_iff' measurableSet_ball).mp (SmoothBallMultiplier.multiply_ae b r φ φ.continuous R)
  filter_upwards [LpZeroExtensionLinear.map_ae volume (ball b r) measurableSet_ball 2
    (SmoothBallMultiplier.multiply b r φ φ.continuous R),hm] with x he hm
  rw [he]
  by_cases hx : x∈ball b r
  · rw [indicator_of_mem hx _]
    exact hm hx
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hφ ht))
    simp only [indicator_of_notMem hx,hz,zero_smul]

theorem sq_norm_recover_le {b : Domain} (η : ContDiffBump b) (Q : Values rank w) (C : Gradients rank w) (i k : Fin 4) :
    ‖recover w hInv η Q C i k‖^2≤RelativeCutoffInverseBounds.constant (rank := rank) w hInv i k*
      ((∑ z : Pair,‖Q z‖^2)+(∑ z : Pair,‖C z‖^2)) := by
  let α : Pair×Fin 4 → ℝ := fun z => Geometry.GeometricRelativeDerivativeNativeTransport.valueCoefficient
    (rank := rank) v i k z.1.1 z.1.2 z.2
  let β : Pair×Fin 4 → ℝ := fun z => Geometry.GeometricRelativeDerivativeNativeTransport.relativeCoefficient
    (rank := rank) v i k z.1.1 z.1.2
  let q : Pair×Fin 4 → ℝ := fun z => ‖Q z.1‖
  let c : Pair×Fin 4 → ℝ := fun z => ‖C z.1‖
  have hn : ‖recover w hInv η Q C i k‖≤∑ z : Pair×Fin 4,(α z*q z+β z*c z) := by
    simpa only [Fintype.sum_prod_type,α,β,q,c] using norm_recover_le w hInv η Q C i k
  have he := RelativeCutoffInverseBounds.weighted_square α β q c (norm_nonneg _) hn
  have hq : (∑ z : Pair×Fin 4,(q z)^2)=4*∑ z : Pair,‖Q z‖^2 := by
    simp only [Fintype.sum_prod_type,q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    norm_num
  have hc : (∑ z : Pair×Fin 4,(c z)^2)=4*∑ z : Pair,‖C z‖^2 := by
    simp only [Fintype.sum_prod_type,c,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    norm_num
  rw [hq,hc] at he
  have hs : ‖recover w hInv η Q C i k‖^2≤RelativeCutoffInverseBounds.valueSquares (rank := rank) w hInv i k*
      (∑ z : Pair,‖Q z‖^2)+RelativeCutoffInverseBounds.relativeSquares (rank := rank) w hInv i k*(∑ z : Pair,‖C z‖^2) := by
    exact he.trans_eq (by
      dsimp only [RelativeCutoffInverseBounds.valueSquares,RelativeCutoffInverseBounds.relativeSquares,α,β]
      simp only [Fintype.sum_prod_type]
      ring)
  have hQ : 0≤∑ z : Pair,‖Q z‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : 0≤∑ z : Pair,‖C z‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha := RelativeCutoffInverseBounds.valueSquares_nonneg (rank := rank) w hInv i k
  have hb := RelativeCutoffInverseBounds.relativeSquares_nonneg (rank := rank) w hInv i k
  have hcrossQ := mul_nonneg ha hC
  have hcrossC := mul_nonneg hb hQ
  unfold RelativeCutoffInverseBounds.constant
  nlinarith only [hs,hQ,hC,hcrossQ,hcrossC]

end
end YangMillsUniqueness.Spatial.RelativeCutoffInverseRecovery

namespace YangMillsUniqueness.Geometry.GeometricRelativeCutoffInverseRecovery
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
  (hpU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU v t)) (hr : 0<r)
local notation "e" => ConstructedCommonHodgeWindow.inner U V d (1/64 : ℝ)
local notation "w" => NormalizedChartTransitionWindow.window e
local notation "hi" => NormalizedChartTransitionWindow.inverse_smooth (CompactBundleCover.centers i) q
local notation "φ" => GeometricPhysicalHodgeCutoffData.energyCutoff G c i hBU u v U V d
local notation "η" => GeometricPhysicalHodgeCutoffData.outerCutoff G c i hBU u v U V d
local notation "ψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff G c i hBU u v U V d
set_option linter.defProp false in
def cutoffContinuous : ContinuousOn ψ (w).chart.source :=
  (GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d).continuous.continuousOn
local notation "hψ" => cutoffContinuous G c i hBU u v U V d

def localizedValue (t : ℝ) : RelativeCutoffInverseRecovery.Values rank w :=
  RelativeCutoffInverseRecovery.weightedValues w hψ (NormalizedRelativeCutoffInverseRecovery.commonValue U V e t)
def localizedRelative (t : ℝ) : RelativeCutoffInverseRecovery.Gradients rank w :=
  RelativeCutoffInverseRecovery.weightedGradients w hψ (NormalizedRelativeCutoffInverseRecovery.commonRelative U V hpU hpV hr e t)
def nativeLocalized (t : ℝ) (j k : Fin 4) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  SmoothBallMultiplier.multiply b r φ (φ).continuous (ConstructedCovariantCurvatureDifference.relative U V hpU hpV hr j k t)
def inverseResult (t : ℝ) (j k : Fin 4) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  RelativeCutoffInverseRecovery.recover w hi η (localizedValue G c i hBU u v U V d t)
    (localizedRelative G c i hBU u v U V d hpU hpV hr t) j k

theorem native_zeroExtension_eq_inverse (t : ℝ) (j k : Fin 4) :
    LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2
      (nativeLocalized G c i hBU u v U V d hpU hpV hr t j k)=inverseResult G c i hBU u v U V d hpU hpV hr t j k := by
  have hs := GeometricPhysicalHodgeCutoffData.energy_support_image G c i hBU u v U V d
  have hb := hs.trans (NormalizedChartTransitionWindow.window_image e)
  have hn := RelativeCutoffInverseRecovery.native_cutoff_ae φ hb
    (ConstructedCovariantCurvatureDifference.relative U V hpU hpV hr j k t)
  have hiR := RelativeCutoffInverseRecovery.recover_weighted_ae w hi hψ η φ
    (NormalizedRelativeCutoffInverseRecovery.commonValue U V e t)
    (NormalizedRelativeCutoffInverseRecovery.commonRelative U V hpU hpV hr e t) j k
    (ConstructedCovariantCurvatureDifference.relative U V hpU hpV hr j k t)
    (NormalizedRelativeCutoffInverseRecovery.assembly_native_ae U V hpU hpV hr e t j k) hs
    (fun y hy => GeometricPhysicalHodgeCutoffData.normalizedCutoff_eq G c i hBU u v U V d hy)
    (GeometricPhysicalHodgeCutoffData.weighted_outer_one G c i hBU u v U V d)
  exact Lp.ext (hn.trans hiR.symm)

theorem norm_nativeLocalized_eq_inverse (t : ℝ) (j k : Fin 4) :
    ‖nativeLocalized G c i hBU u v U V d hpU hpV hr t j k‖=‖inverseResult G c i hBU u v U V d hpU hpV hr t j k‖ :=
  (LpZeroExtensionLinear.norm_map volume (ball b r) measurableSet_ball 2 _).symm.trans
    (congrArg norm (native_zeroExtension_eq_inverse G c i hBU u v U V d hpU hpV hr t j k))

def inverseConstant (j k : Fin 4) : ℝ := RelativeCutoffInverseBounds.constant (rank := rank) w hi j k
theorem inverseConstant_pos (j k : Fin 4) : 0 < inverseConstant G c i hBU u v U V d j k :=
  RelativeCutoffInverseBounds.constant_pos (rank := rank) w hi j k

theorem sq_norm_nativeLocalized_le (t : ℝ) (j k : Fin 4) :
    ‖nativeLocalized G c i hBU u v U V d hpU hpV hr t j k‖^2 ≤ inverseConstant G c i hBU u v U V d j k*
      ((∑ z : RelativeCutoffInverseRecovery.Pair,‖localizedValue G c i hBU u v U V d t z‖^2)+
       (∑ z : RelativeCutoffInverseRecovery.Pair,‖localizedRelative G c i hBU u v U V d hpU hpV hr t z‖^2)) := by
  exact (congrArg (fun a : ℝ => a^2) (norm_nativeLocalized_eq_inverse G c i hBU u v U V d hpU hpV hr t j k)).le.trans
    (RelativeCutoffInverseRecovery.sq_norm_recover_le w hi η (localizedValue G c i hBU u v U V d t)
      (localizedRelative G c i hBU u v U V d hpU hpV hr t) j k)

end
end YangMillsUniqueness.Geometry.GeometricRelativeCutoffInverseRecovery
