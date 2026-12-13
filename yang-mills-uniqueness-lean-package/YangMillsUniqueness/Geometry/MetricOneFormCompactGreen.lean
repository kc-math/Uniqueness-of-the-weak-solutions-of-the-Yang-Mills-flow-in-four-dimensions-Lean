import YangMillsUniqueness.Geometry.MetricOneFormWeitzenbock
import YangMillsUniqueness.Geometry.CompactSupportHodge
import YangMillsUniqueness.Geometry.ManifoldIntrinsicEnergy
import YangMillsUniqueness.Spatial.LocalSmoothScalarMultiplier
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Genuine compact metric one-form Green testing. The differentiated
one-form is a GENERAL two-tensor, so its output Christoffel action is kept. -/
namespace YangMillsUniqueness.Geometry.MetricOneFormCompactGreen
noncomputable section
open CoordinateCurvature CoordinateCovariant CoordinateGauge Set Filter MeasureTheory
open MetricCurvatureNoether MetricCodifferentialFluxIdentity MetricOneFormWeitzenbock
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open Spatial WeakCoulombAlignment
open scoped ContDiff Topology BigOperators Matrix
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

def weightedTensor (ρ : ℝ) (H : Mat) (F : Fin 4 → Fin 4 → MatrixFiber rank)
    (n i : Fin 4) : MatrixFiber rank :=
  ∑ m : Fin 4,∑ j : Fin 4,(ρ*(H m n*H j i)) • F m j

theorem output_slot_reindex (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (F : Fin 4 → Fin 4 → MatrixFiber rank) (l : Fin 4) :
    (∑ i : Fin 4,∑ k : Fin 4,∑ n : Fin 4,∑ a : Fin 4,
      (ρ*(H i n*H k a*Γ n l a)) • F i k)=
      ∑ n : Fin 4,∑ a : Fin 4,Γ n l a • weightedTensor ρ H F n a := by
  rw [sum_two_two]
  simp only [weightedTensor,Finset.smul_sum,smul_smul]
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

theorem coefficient_lower_contract_full (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (F : Fin 4 → Fin 4 → MatrixFiber rank) (l : Fin 4) :
    (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,coefficientVariation ρ H Γ n i k n l • F i k)=
      -(∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) •
        (∑ a : Fin 4,Γ n a i • F a k))-
      (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) •
        (∑ a : Fin 4,Γ n a k • F i a))-
      ∑ n : Fin 4,∑ a : Fin 4,Γ n l a • weightedTensor ρ H F n a := by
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
        output_slot_reindex ρ H Γ F l]

theorem algebraicFlux_full (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (F : Fin 4 → Fin 4 → MatrixFiber rank)
    (C : Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank) (l : Fin 4) :
    algebraicFlux ρ H Γ F C l=
      (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,(ρ*(H i n*H k l)) • corrected Γ F C n i k)-
        ∑ n : Fin 4,∑ a : Fin 4,Γ n l a • weightedTensor ρ H F n a := by
  simp only [algebraicFlux,Finset.sum_add_distrib]
  rw [coefficient_lower_contract_full ρ H Γ hΓ F l]
  simp only [corrected,smul_sub,Finset.sum_sub_distrib]
  abel

/-- The commutator acts skew-adjointly for an actual skew connection. -/
theorem derivative_inner (A : MatrixConnection rank)
    (f g : EuclideanFour → MatrixFiber rank) {x : EuclideanFour}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 4) (hA : (A x i).transpose= -A x i) :
    testDerivative (fun y => inner ℝ (f y) (g y)) x i=
      inner ℝ (derivative A f x i) (g x)+inner ℝ (f x) (derivative A g x i) := by
  unfold testDerivative derivative
  rw [fderiv_inner_apply ℝ hf hg]
  simp only [inner_add_left,inner_add_right,
    SkewLieProjection.inner_commutator_skew _ _ _ hA]
  simp only [EuclideanSpace.basisFun_apply]
  ring

theorem test_slot_reindex (Γ : Fin 4 → Mat) (Q : Fin 4 → MatrixFiber rank)
    (W : Fin 4 → Fin 4 → MatrixFiber rank) :
    (∑ i : Fin 4,inner ℝ (Q i) (∑ n : Fin 4,∑ a : Fin 4,Γ n i a • W n a))=
      ∑ n : Fin 4,∑ i : Fin 4,inner ℝ (∑ a : Fin 4,Γ n a i • Q a) (W n i) := by
  simp only [inner_sum,real_inner_smul_right,sum_inner,real_inner_smul_left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  exact Finset.sum_comm

/-- Local smoothness and literal vanishing outside a compact subset suffice
for global smoothness; no extension of the bare metric/source is assumed. -/
theorem smooth_compact_of_local_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U K : Set EuclideanFour} (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    {f : EuclideanFour → V} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hz : ∀ x∉K,f x=0) : ContDiff ℝ (⊤ : ℕ∞) f∧HasCompactSupport f := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈U
    · exact hf.contDiffAt (hU.mem_nhds hx)
    · have hxK : x∉K := fun h => hx (hKU h)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hz y hy
  · have hs : tsupport f⊆K := closure_minimal (fun x hx => by
      by_contra hn
      exact hx (hz x hn)) hK.isClosed
    exact hK.of_isClosed_subset isClosed_closure hs

/-- The integral of a compact smooth scalar coordinate derivative is zero.
Every integrability premise is produced from compact support. -/
theorem integral_testDerivative_zero {f : EuclideanFour → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i : Fin 4) :
    (∫ x,testDerivative f x i)=0 := by
  have hd : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) volume :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ _)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : EuclideanFour => (1 : ℝ)) (g := f) (v := EuclideanSpace.single i 1)
    (by simpa only [fderiv_const_apply,zero_apply,zero_mul] using
      (integrable_fun_zero EuclideanFour ℝ volume))
    (by simpa only [one_mul] using hd)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hf.differentiable (by simp)) x)
  simpa only [testDerivative,fderiv_const_apply,zero_apply,zero_mul,
    one_mul,integral_zero,neg_zero] using he

theorem test_zero_off {K : Set EuclideanFour}
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (hQK : ∀ i,tsupport (fun y => Q y i)⊆K) {x : EuclideanFour} (hx : x∉K) (i : Fin 4) :
    Q x i=0 := by
  have hn : x∉tsupport (fun y => Q y i) := fun h => hx (hQK i h)
  exact image_eq_zero_of_notMem_tsupport (f := fun y => Q y i) hn

theorem oneDerivative_zero_off (g : MetricChristoffelCurvature.MetricField)
    (A : MatrixConnection rank) {K : Set EuclideanFour}
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (hQK : ∀ i,tsupport (fun y => Q y i)⊆K) {x : EuclideanFour} (hx : x∉K) (n i : Fin 4) :
    oneDerivative g A Q x n i=0 := by
  have hn : x∉tsupport (fun y => Q y i) := fun h => hx (hQK i h)
  simp only [oneDerivative,derivative,fderiv_of_notMem_tsupport ℝ hn,
    zero_apply,test_zero_off Q hQK hx,Ring.lie_def,mul_zero,zero_mul,
    sub_self,add_zero,smul_zero,Finset.sum_const_zero]

theorem oneDerivative_smul (g : MetricChristoffelCurvature.MetricField)
    (A : MatrixConnection rank) (f : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hf : DifferentiableAt ℝ f x) (hP : ∀ i,DifferentiableAt ℝ (fun y => P y i) x) (n i : Fin 4) :
    oneDerivative g A (fun y a => f y • P y a) x n i=
      testDerivative f x n • P x i+f x • oneDerivative g A P x n i := by
  unfold oneDerivative
  rw [NodeIntrinsicCurvatureDerivative.covDerivative_smul A _ _ x hf (hP i)]
  have he : (∑ a : Fin 4,MetricChristoffelCurvature.christoffel g x a n i • (f x • P x a))=
      f x • ∑ a : Fin 4,MetricChristoffelCurvature.christoffel g x a n i • P x a := by
    simp only [Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_comm]
  rw [he,smul_sub]
  abel

theorem testDerivative_square (φ : EuclideanFour → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : EuclideanFour) (n : Fin 4) :
    testDerivative (fun y => φ y^2) x n=2*φ x*testDerivative φ x n := by
  rw [show (fun y => φ y^2)=(fun y => φ y*φ y) from funext (fun _ => pow_two _),
    WeakCutoff.testDerivative_mul hφ hφ]
  ring

def squareTest (φ : EuclideanFour → ℝ) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (i : Fin 4) : MatrixFiber rank := φ x^2 • P x i

theorem squareTest_support (φ : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (i : Fin 4) :
    tsupport (fun y => squareTest φ P y i)⊆tsupport φ := by
  apply (tsupport_smul_subset_left (fun y => φ y^2) (fun y => P y i)).trans
  simpa only [pow_two] using (tsupport_mul_subset_left (f := φ) (g := φ))

section Manifold
open Bundle Manifold ManifoldTangentMetric
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  (p : M)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem metricFluxTensor_eq_weighted (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (n i : Fin 4) : metricFluxTensor p T x n i=
      weightedTensor (ChartMetricGram.density (metric p) x) ((metric p x)⁻¹) (T x) n i := rfl

/-- The full output connection action is retained for arbitrary two-tensors. -/
theorem metricFluxTensor_divergence_full (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hT : ∀ i k,DifferentiableAt ℝ (fun y => T y i k) x) (l : Fin 4) :
    fluxDivergence A (metricFluxTensor p T) x l=
      (∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
        MetricCurvatureFluxCoefficients.coefficient p i k n l x • tensorDerivative (metric p) A T x n i k)-
        ∑ n : Fin 4,∑ a : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x l n a •
          metricFluxTensor p T x n a := by
  rw [metricFluxTensor_divergence p A T hx hT l]
  have he := algebraicFlux_full (ChartMetricGram.density (metric p) x) ((metric p x)⁻¹)
    (gammaMatrix (metric p) x) (actual_gamma_sym p x) (T x)
    (fun i k n => derivative A (fun y => T y i k) x n) l
  simpa only [algebraicFlux,actual_coefficient_derivative p hx,
    MetricCurvatureFluxCoefficients.coefficient,corrected,gammaMatrix,
    tensorDerivative,metricFluxTensor_eq_weighted] using he

def scalarFlux (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (n : Fin 4) : ℝ :=
  ∑ i : Fin 4,inner ℝ (Q x i) (metricFluxTensor p T x n i)

def tensorTesting (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) (x : EuclideanFour) : ℝ :=
  ∑ n : Fin 4,∑ i : Fin 4,inner ℝ (oneDerivative (metric p) A Q x n i)
    (metricFluxTensor p T x n i)

def tracedTesting (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) (x : EuclideanFour) : ℝ :=
  ∑ i : Fin 4,inner ℝ (Q x i) (∑ n : Fin 4,∑ m : Fin 4,∑ j : Fin 4,
    MetricCurvatureFluxCoefficients.coefficient p m j n i x • tensorDerivative (metric p) A T x n m j)

/-- Actual scalar divergence, including cancellation of the output and
one-form test Christoffel actions. No skewness of the two-tensor is used. -/
theorem scalarFlux_divergence (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hQ : ∀ i,DifferentiableAt ℝ (fun y => Q y i) x)
    (hT : ∀ i k,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => T y i k) x)
    (hA : ∀ n,(A x n).transpose= -A x n) :
    (∑ n : Fin 4,testDerivative (fun y => scalarFlux p Q T y n) x n)=
      tensorTesting p A Q T x+tracedTesting p A Q T x := by
  have hd (n i : Fin 4) : DifferentiableAt ℝ (fun y => metricFluxTensor p T y n i) x :=
    (metricFluxTensor_smoothAt p T hx hT n i).differentiableAt (by simp)
  have he : (∑ n : Fin 4,testDerivative (fun y => scalarFlux p Q T y n) x n)=
      (∑ n : Fin 4,∑ i : Fin 4,inner ℝ (derivative A (fun y => Q y i) x n)
        (metricFluxTensor p T x n i))+
      ∑ i : Fin 4,inner ℝ (Q x i) (fluxDivergence A (metricFluxTensor p T) x i) := by
    simp only [scalarFlux,testDerivative]
    simp_rw [fderiv_fun_sum (fun i _ => (hQ i).inner ℝ (hd _ i)),
      sum_apply]
    change (∑ n : Fin 4,∑ i : Fin 4,testDerivative
      (fun y => inner ℝ (Q y i) (metricFluxTensor p T y n i)) x n)=_
    simp_rw [derivative_inner A _ _ (hQ _) (hd _ _) _ (hA _)]
    simp only [Finset.sum_add_distrib,fluxDivergence,inner_sum]
    exact congrArg (fun z : ℝ =>
      (∑ n : Fin 4,∑ i : Fin 4,inner ℝ (derivative A (fun y => Q y i) x n)
        (metricFluxTensor p T x n i))+z)
      (Finset.sum_comm : (∑ n : Fin 4,∑ i : Fin 4,inner ℝ (Q x i)
        (derivative A (fun y => metricFluxTensor p T y n i) x n))=_)
  rw [he]
  simp_rw [metricFluxTensor_divergence_full p A T hx
    (fun i k => (hT i k).differentiableAt (by simp)),inner_sub_right,Finset.sum_sub_distrib]
  rw [test_slot_reindex]
  simp only [tensorTesting,tracedTesting,oneDerivative,inner_sub_left,Finset.sum_sub_distrib]
  abel

theorem tensorDerivative_smoothAt (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hT : ∀ i k,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => T y i k) x) (n i k : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => tensorDerivative (metric p) A T y n i k) x := by
  have hΓ (a b c : Fin 4) := (NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) a b c).contDiffAt
    ((chartAt EuclideanFour p).open_target.mem_nhds hx)
  exact ((covariant_smoothAt A hA (fun y => T y i k) (hT i k) n).sub
    (ContDiffAt.sum (fun a _ => (hΓ a n i).smul (hT a k)))).sub
    (ContDiffAt.sum (fun a _ => (hΓ a n k).smul (hT i a)))

section CompactTest
variable {U K : Set EuclideanFour} (hU : IsOpen U) (hK : IsCompact K)
  (hKU : K⊆U) (hTarget : U⊆(chartAt EuclideanFour p).target)
  (A : MatrixConnection rank) (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
  (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
  (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
  (hQ : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun y => Q y i))
  (hQK : ∀ i,tsupport (fun y => Q y i)⊆K)
  (hT : ∀ i k,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T y i k) U)

include hU hK hKU hTarget hQ hQK hT in
theorem scalarFlux_smooth_compact (n : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => scalarFlux p Q T y n)∧
      HasCompactSupport (fun y => scalarFlux p Q T y n) := by
  apply smooth_compact_of_local_zero hU hK hKU
  · rw [hU.contDiffOn_iff]
    intro x hx
    exact ContDiffAt.sum (fun i _ => (hQ i).contDiffAt.inner ℝ
      (metricFluxTensor_smoothAt p T (hTarget hx)
        (fun a b => (hT a b).contDiffAt (hU.mem_nhds hx)) n i))
  · intro x hx
    simp only [scalarFlux,test_zero_off Q hQK hx,inner_zero_left,Finset.sum_const_zero]

include hU hK hKU hTarget hA hQ hQK hT in
theorem tensorTesting_smooth_compact :
    ContDiff ℝ (⊤ : ℕ∞) (tensorTesting p A Q T)∧HasCompactSupport (tensorTesting p A Q T) := by
  apply smooth_compact_of_local_zero hU hK hKU
  · rw [hU.contDiffOn_iff]
    intro x hx
    exact ContDiffAt.sum (fun n _ => ContDiffAt.sum (fun i _ =>
      (oneDerivative_smoothAt p A Q (hTarget hx)
        (fun a => (hA a).contDiffAt (hU.mem_nhds hx)) (fun a => (hQ a).contDiffAt) n i).inner ℝ
      (metricFluxTensor_smoothAt p T (hTarget hx)
        (fun a b => (hT a b).contDiffAt (hU.mem_nhds hx)) n i)))
  · intro x hx
    simp only [tensorTesting,oneDerivative_zero_off _ A Q hQK hx,inner_zero_left,
      Finset.sum_const_zero]

include hU hK hKU hTarget hA hQ hQK hT in
theorem tracedTesting_smooth_compact :
    ContDiff ℝ (⊤ : ℕ∞) (tracedTesting p A Q T)∧HasCompactSupport (tracedTesting p A Q T) := by
  apply smooth_compact_of_local_zero hU hK hKU
  · rw [hU.contDiffOn_iff]
    intro x hx
    exact ContDiffAt.sum (fun i _ => (hQ i).contDiffAt.inner ℝ
      (ContDiffAt.sum (fun n _ => ContDiffAt.sum (fun m _ => ContDiffAt.sum (fun j _ =>
        ((MetricCurvatureFluxCoefficients.smooth p m j n i).contDiffAt
          ((chartAt EuclideanFour p).open_target.mem_nhds (hTarget hx))).smul
        (tensorDerivative_smoothAt p A T (hTarget hx)
          (fun a => (hA a).contDiffAt (hU.mem_nhds hx))
          (fun a b => (hT a b).contDiffAt (hU.mem_nhds hx)) n m j))))))
  · intro x hx
    simp only [tracedTesting,test_zero_off Q hQK hx,inner_zero_left,Finset.sum_const_zero]

include hK hQK in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem scalarFlux_support (n : Fin 4) : tsupport (fun y => scalarFlux p Q T y n)⊆K := by
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (by simp only [scalarFlux,test_zero_off Q hQK hn,inner_zero_left,Finset.sum_const_zero])

include hU hK hKU hTarget hQ hQK hT in
theorem scalarFlux_derivative_integrable (n : Fin 4) :
    Integrable (fun x => testDerivative (fun y => scalarFlux p Q T y n) x n) volume := by
  obtain ⟨hf,hs⟩ := scalarFlux_smooth_compact p hU hK hKU hTarget Q T hQ hQK hT n
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ _)

include hU hK hKU hTarget hA hQ hQK hT in
/-- Green testing against a genuine compact smooth one-form, with actual
metric compatibility and every integrability premise proved. -/
theorem compact_green (hSkew : ∀ x∈U,∀ n,(A x n).transpose= -A x n) :
    (∫ x,tracedTesting p A Q T x)= -(∫ x,tensorTesting p A Q T x) := by
  obtain ⟨hI,hIs⟩ := tensorTesting_smooth_compact p hU hK hKU hTarget A Q T hA hQ hQK hT
  obtain ⟨hJ,hJs⟩ := tracedTesting_smooth_compact p hU hK hKU hTarget A Q T hA hQ hQK hT
  have hIi : Integrable (tensorTesting p A Q T) volume :=
    hI.continuous.integrable_of_hasCompactSupport hIs
  have hJi : Integrable (tracedTesting p A Q T) volume :=
    hJ.continuous.integrable_of_hasCompactSupport hJs
  have hp (x : EuclideanFour) :
      (∑ n : Fin 4,testDerivative (fun y => scalarFlux p Q T y n) x n)=
        tensorTesting p A Q T x+tracedTesting p A Q T x := by
    by_cases hx : x∈U
    · exact scalarFlux_divergence p A Q T (hTarget hx)
        (fun i => (hQ i).differentiable (by simp) x)
        (fun i k => (hT i k).contDiffAt (hU.mem_nhds hx)) (hSkew x hx)
    · have hxK : x∉K := fun h => hx (hKU h)
      have hn (n : Fin 4) : x∉tsupport (fun y => scalarFlux p Q T y n) :=
        fun h => hxK (scalarFlux_support p hK Q T hQK n h)
      simp only [testDerivative,fderiv_of_notMem_tsupport ℝ (hn _),zero_apply,
        tensorTesting,tracedTesting,oneDerivative_zero_off _ A Q hQK hxK,
        test_zero_off Q hQK hxK,inner_zero_left,Finset.sum_const_zero,add_zero]
  have hz : (∫ x,∑ n : Fin 4,testDerivative (fun y => scalarFlux p Q T y n) x n)=0 := by
    rw [integral_finsetSum _ (fun n _ => scalarFlux_derivative_integrable p hU hK hKU hTarget Q T hQ hQK hT n)]
    simp only [integral_testDerivative_zero
      (scalarFlux_smooth_compact p hU hK hKU hTarget Q T hQ hQK hT _).1
      (scalarFlux_smooth_compact p hU hK hKU hTarget Q T hQ hQK hT _).2,
      Finset.sum_const_zero]
  have he : (0 : ℝ)=(∫ x,tensorTesting p A Q T x)+(∫ x,tracedTesting p A Q T x) := by
    calc
      _ = ∫ x,∑ n : Fin 4,testDerivative (fun y => scalarFlux p Q T y n) x n := hz.symm
      _ = ∫ x,tensorTesting p A Q T x+tracedTesting p A Q T x :=
        integral_congr_ae (Eventually.of_forall hp)
      _ = _ := integral_add hIi hJi
  linarith

end CompactTest

/-- The literal density-weighted intrinsic one-form pairing. -/
def oneDensity (Q P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) : ℝ :=
  ChartMetricGram.density (metric p) x*(∑ i : Fin 4,∑ j : Fin 4,(metric p x)⁻¹ i j*
    inner ℝ (Q x i) (P x j))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
/-- The trace in the compact Green identity is exactly the actual rough
trace paired with the same one-form and the genuine density/cometric. -/
theorem tracedTesting_eq_roughTrace (A : MatrixConnection rank)
    (Q P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) :
    tracedTesting p A Q (fun y n i => oneDerivative (metric p) A P y n i) x=
      oneDensity p Q (roughTrace p A P) x := by
  simp only [tracedTesting,oneDensity,roughTrace,secondOne,inner_sum,real_inner_smul_right,
    MetricCurvatureFluxCoefficients.coefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←sum_first_last_three]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [MetricOneFormFluxCoefficients.inverse_symmetric p hx m n,
    MetricOneFormFluxCoefficients.inverse_symmetric p hx j i]
  ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem oneDensity_symm (Q P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) : oneDensity p Q P x=oneDensity p P Q x := by
  unfold oneDensity
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [MetricOneFormFluxCoefficients.inverse_symmetric p hx j i,real_inner_comm]

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem oneDensity_eq_riemannian (Q P : EuclideanFour → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target) :
    oneDensity p Q P x=RiemannianChartVolume.density p x*
      (∑ i : Fin 4,∑ j : Fin 4,(metric p x)⁻¹ i j*inner ℝ (Q x i) (P x j)) := by
  rw [RiemannianChartVolume.density_eq p hx]
  rfl

section RoughGreen
variable {U K : Set EuclideanFour} (hU : IsOpen U) (hK : IsCompact K)
  (hKU : K⊆U) (hTarget : U⊆(chartAt EuclideanFour p).target)
  (A : MatrixConnection rank) (Q P : EuclideanFour → Fin 4 → MatrixFiber rank)
  (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
  (hQ : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun y => Q y i))
  (hQK : ∀ i,tsupport (fun y => Q y i)⊆K)
  (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => P y i) U)

include hU hTarget hA hP in
theorem gradient_smoothOn (n i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y => oneDerivative (metric p) A P y n i) U := by
  rw [hU.contDiffOn_iff]
  intro x hx
  exact oneDerivative_smoothAt p A P (hTarget hx)
    (fun a => (hA a).contDiffAt (hU.mem_nhds hx))
    (fun a => (hP a).contDiffAt (hU.mem_nhds hx)) n i

include hKU hTarget hQK in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem roughTesting_eq (x : EuclideanFour) :
    oneDensity p Q (roughTrace p A P) x=
      tracedTesting p A Q (fun y n i => oneDerivative (metric p) A P y n i) x := by
  by_cases hx : x∈U
  · exact (tracedTesting_eq_roughTrace p A Q P (hTarget hx)).symm
  · have hxK : x∉K := fun h => hx (hKU h)
    simp only [oneDensity,tracedTesting,test_zero_off Q hQK hxK,inner_zero_left,mul_zero,
      Finset.sum_const_zero]

include hU hK hKU hTarget hA hQ hQK hP in
theorem roughTesting_integrable : Integrable (oneDensity p Q (roughTrace p A P)) volume := by
  obtain ⟨hf,hs⟩ := tracedTesting_smooth_compact p hU hK hKU hTarget A Q _ hA hQ hQK
    (gradient_smoothOn p hU hTarget A P hA hP)
  exact (hf.continuous.integrable_of_hasCompactSupport hs).congr
    (Eventually.of_forall (fun x => (roughTesting_eq p hKU hTarget A Q P hQK x).symm))

include hU hK hKU hTarget hA hQ hQK hP in
theorem compact_rough_green (hSkew : ∀ x∈U,∀ n,(A x n).transpose= -A x n) :
    (∫ x,oneDensity p Q (roughTrace p A P) x)=
      -(∫ x,tensorTesting p A Q (fun y n i => oneDerivative (metric p) A P y n i) x) := by
  rw [show oneDensity p Q (roughTrace p A P)=
      tracedTesting p A Q (fun y n i => oneDerivative (metric p) A P y n i) from
    funext (roughTesting_eq p hKU hTarget A Q P hQK)]
  exact compact_green p hU hK hKU hTarget A Q _ hA hQ hQK
    (gradient_smoothOn p hU hTarget A P hA hP) hSkew
end RoughGreen

def gradientDensity (A : MatrixConnection rank) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) : ℝ :=
  tensorTesting p A P (fun y n i => oneDerivative (metric p) A P y n i) x

def annularDensity (A : MatrixConnection rank) (φ : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) : ℝ :=
  ∑ n : Fin 4,∑ i : Fin 4,(2*φ x*testDerivative φ x n)*inner ℝ (P x i)
    (metricFluxTensor p (fun y n i => oneDerivative (metric p) A P y n i) x n i)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem oneDensity_squareTest (φ : EuclideanFour → ℝ)
    (Q P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) :
    oneDensity p (squareTest φ Q) P x=φ x^2*oneDensity p Q P x := by
  simp only [oneDensity,squareTest,real_inner_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem squareTest_gradientTesting_at (A : MatrixConnection rank) (φ : EuclideanFour → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hP : ∀ i,DifferentiableAt ℝ (fun y => P y i) x) :
    tensorTesting p A (squareTest φ P) (fun y n i => oneDerivative (metric p) A P y n i) x=
      φ x^2*gradientDensity p A P x+annularDensity p A φ P x := by
  have hd (n i : Fin 4) : oneDerivative (metric p) A (squareTest φ P) x n i=
      (2*φ x*testDerivative φ x n) • P x i+φ x^2 • oneDerivative (metric p) A P x n i := by
    exact (oneDerivative_smul (metric p) A (fun y => φ y^2) P
      ((hφ.pow 2).differentiable (by simp) x) hP n i).trans
      (by rw [testDerivative_square φ hφ])
  simp only [tensorTesting,hd,inner_add_left,real_inner_smul_left,Finset.sum_add_distrib,
    gradientDensity,annularDensity,Finset.mul_sum]
  ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
/-- The dissipation is the genuine ordered intrinsic two-tensor norm,
with one copy of the actual volume density and no two-form factor 1/2. -/
theorem gradientDensity_eq_normSq (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) :
    gradientDensity p A P x=ChartMetricGram.density (metric p) x*
      ManifoldIntrinsicEnergy.tensorNormSq p x (fun n i => oneDerivative (metric p) A P x n i) := by
  simp only [gradientDensity,tensorTesting,metricFluxTensor,inner_sum,real_inner_smul_right,
    MetricCurvatureFluxCoefficients.coefficient,ManifoldIntrinsicEnergy.tensorNormSq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [MetricOneFormFluxCoefficients.inverse_symmetric p hx m n,
    MetricOneFormFluxCoefficients.inverse_symmetric p hx j i]
  ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem gradientDensity_nonneg (A : MatrixConnection rank)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) : 0≤gradientDensity p A P x := by
  rw [gradientDensity_eq_normSq p A P hx]
  exact mul_nonneg (ChartMetricGram.density_nonneg _ _)
    (ManifoldIntrinsicEnergy.tensor_nonneg p hx _)

section Cutoff
variable {U : Set EuclideanFour} (hU : IsOpen U)
  (hTarget : U⊆(chartAt EuclideanFour p).target)
  (A : MatrixConnection rank) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
  (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
  (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => P y i) U)
  (φ : EuclideanFour → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
  (hφs : HasCompactSupport φ) (hφU : tsupport φ⊆U)

include hU hP hφ hφU in
theorem squareTest_smooth (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => squareTest φ P y i) := by
  have hs : tsupport (fun y => φ y^2)⊆tsupport φ := by
    simpa only [pow_two] using (tsupport_mul_subset_left (f := φ) (g := φ))
  exact LocalSmoothScalarMultiplier.smooth_smul_on_support hU (hφ.pow 2) (hP i) (hs.trans hφU)

include hU hP hφ hφU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem squareTest_gradientTesting (x : EuclideanFour) :
    tensorTesting p A (squareTest φ P) (fun y n i => oneDerivative (metric p) A P y n i) x=
      φ x^2*gradientDensity p A P x+annularDensity p A φ P x := by
  by_cases hx : x∈U
  · exact squareTest_gradientTesting_at p A φ hφ P
      (fun i => ((hP i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  · have hn : x∉tsupport φ := fun h => hx (hφU h)
    have hz : φ x=0 := image_eq_zero_of_notMem_tsupport hn
    simp only [tensorTesting,oneDerivative_zero_off _ A (squareTest φ P)
      (squareTest_support φ P) hn,inner_zero_left,Finset.sum_const_zero,hz,zero_pow (by norm_num : 2≠0),
      zero_mul,annularDensity,mul_zero,add_zero]

include hU hTarget hA hP in
theorem gradientDensity_smoothOn : ContDiffOn ℝ (⊤ : ℕ∞) (gradientDensity p A P) U := by
  rw [hU.contDiffOn_iff]
  intro x hx
  have hg (n i : Fin 4) := oneDerivative_smoothAt p A P (hTarget hx)
    (fun a => (hA a).contDiffAt (hU.mem_nhds hx))
    (fun a => (hP a).contDiffAt (hU.mem_nhds hx)) n i
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ∑ n : Fin 4,∑ i : Fin 4,
    inner ℝ (oneDerivative (metric p) A P y n i)
      (metricFluxTensor p (fun z n i => oneDerivative (metric p) A P z n i) y n i)) x
  exact ContDiffAt.sum (fun n _ => ContDiffAt.sum (fun i _ => (hg n i).inner ℝ
    (metricFluxTensor_smoothAt p _ (hTarget hx) hg n i)))

include hU hTarget hA hP hφ hφs hφU in
theorem cutoff_gradient_integrable : Integrable (fun x => φ x^2*gradientDensity p A P x) volume := by
  obtain ⟨hf,hs⟩ := smooth_compact_of_local_zero hU hφs hφU
    ((hφ.pow 2).contDiffOn.mul (gradientDensity_smoothOn p hU hTarget A P hA hP))
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_pow (by norm_num : 2≠0),zero_mul])
  exact hf.continuous.integrable_of_hasCompactSupport hs

include hU hTarget hA hP hφ hφs hφU in
theorem cutoff_rough_integrable :
    Integrable (fun x => φ x^2*oneDensity p P (roughTrace p A P) x) volume := by
  have he := roughTesting_integrable p hU hφs hφU hTarget A (squareTest φ P) P hA
    (squareTest_smooth hU P hP φ hφ hφU) (squareTest_support φ P) hP
  exact he.congr (Eventually.of_forall (oneDensity_squareTest p φ P (roughTrace p A P)))

include hU hTarget hA hP hφ hφs hφU in
theorem cutoff_annular_integrable : Integrable (annularDensity p A φ P) volume := by
  obtain ⟨hf,hs⟩ := tensorTesting_smooth_compact p hU hφs hφU hTarget A (squareTest φ P) _ hA
    (squareTest_smooth hU P hP φ hφ hφU) (squareTest_support φ P)
    (gradient_smoothOn p hU hTarget A P hA hP)
  have hi : Integrable (tensorTesting p A (squareTest φ P)
      (fun y n i => oneDerivative (metric p) A P y n i)) volume :=
    hf.continuous.integrable_of_hasCompactSupport hs
  exact (hi.sub (cutoff_gradient_integrable p hU hTarget A P hA hP φ hφ hφs hφU)).congr
    (Eventually.of_forall (fun x => by
      dsimp only [Pi.sub_apply]
      rw [squareTest_gradientTesting p hU A P hP φ hφ hφU x]
      ring))

include hTarget hφU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem cutoff_gradient_nonneg (x : EuclideanFour) : 0≤φ x^2*gradientDensity p A P x := by
  by_cases hx : x∈U
  · exact mul_nonneg (sq_nonneg _) (gradientDensity_nonneg p A P (hTarget hx))
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h))
    rw [hz,zero_pow (by norm_num : 2≠0),zero_mul]

include hU hTarget hA hP hφ hφs hφU in
/-- Literal rough-trace Green identity for the compact cutoff-square test.
The annular derivative term is present with coefficient exactly 2 φ dφ. -/
theorem cutoff_rough_green (hSkew : ∀ x∈U,∀ n,(A x n).transpose= -A x n) :
    (∫ x,φ x^2*oneDensity p P (roughTrace p A P) x)=
      -(∫ x,φ x^2*gradientDensity p A P x+annularDensity p A φ P x) := by
  have he := compact_rough_green p hU hφs hφU hTarget A (squareTest φ P) P hA
    (squareTest_smooth hU P hP φ hφ hφU) (squareTest_support φ P) hP hSkew
  rw [show oneDensity p (squareTest φ P) (roughTrace p A P)=
      (fun x => φ x^2*oneDensity p P (roughTrace p A P) x) from
    funext (oneDensity_squareTest p φ P (roughTrace p A P)),
    show tensorTesting p A (squareTest φ P) (fun y n i => oneDerivative (metric p) A P y n i)=
      (fun x => φ x^2*gradientDensity p A P x+annularDensity p A φ P x) from
    funext (squareTest_gradientTesting p hU A P hP φ hφ hφU)] at he
  exact he
include hU hTarget hA hP hφ hφs hφU in
theorem cutoff_rough_green_split (hSkew : ∀ x∈U,∀ n,(A x n).transpose= -A x n) :
    (∫ x,φ x^2*oneDensity p P (roughTrace p A P) x)+
      (∫ x,φ x^2*gradientDensity p A P x)= -(∫ x,annularDensity p A φ P x) := by
  have he := cutoff_rough_green p hU hTarget A P hA hP φ hφ hφs hφU hSkew
  rw [integral_add (cutoff_gradient_integrable p hU hTarget A P hA hP φ hφ hφs hφU)
    (cutoff_annular_integrable p hU hTarget A P hA hP φ hφ hφs hφU)] at he
  linarith

end Cutoff

end Manifold

end
end YangMillsUniqueness.Geometry.MetricOneFormCompactGreen
