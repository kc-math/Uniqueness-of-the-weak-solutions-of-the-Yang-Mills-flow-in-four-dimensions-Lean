import YangMillsUniqueness.Geometry.MetricCodifferentialFluxIdentity
import YangMillsUniqueness.Geometry.CoordinateCovariantCommutation
import YangMillsUniqueness.Geometry.MetricOneFormFluxCoefficients
import YangMillsUniqueness.Geometry.MetricCurvatureFluxSkew

/-! Actual local Noether identity for the curvature of a smooth source.
For an arbitrary skew two-tensor the curvature commutator is retained. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureNoether
noncomputable section
open CoordinateCurvature CoordinateCovariant CoordinateGauge Set Filter
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open MetricCodifferentialFluxIdentity
open scoped ContDiff Topology BigOperators Matrix
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

theorem mul_smoothAt {f g : EuclideanFour → MatrixFiber rank} {x : EuclideanFour}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => f y*g y) x := by
  simpa only [Function.comp_def,Reuse.realMultiplication_apply] using
    ((Reuse.realMultiplication (V := MatrixFiber rank)).contDiff.contDiffAt.comp x hf).clm_apply hg

theorem bracket_smoothAt {f g : EuclideanFour → MatrixFiber rank} {x : EuclideanFour}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ⁅f y,g y⁆) x :=
  (mul_smoothAt hf hg).sub (mul_smoothAt hg hf)

theorem covariant_smoothAt (A : MatrixConnection rank) {x : EuclideanFour}
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (φ : EuclideanFour → MatrixFiber rank) (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ x) (i : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => derivative A φ y i) x :=
  ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).add
    (bracket_smoothAt (hA i) hφ)

theorem directional_commute_at {φ : EuclideanFour → MatrixFiber rank} {x : EuclideanFour}
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ x) (v w : EuclideanFour) :
    fderiv ℝ (fun y => fderiv ℝ φ y w) x v=
      fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const w),
    fderiv_clm_apply hd (differentiableAt_const v)]
  have hmin : minSmoothness ℝ 2≤(∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  simpa using hφ.isSymmSndFDerivAt hmin v w

theorem covariant_commute_at (A : MatrixConnection rank) {x : EuclideanFour}
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (φ : EuclideanFour → MatrixFiber rank) (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ x) (i j : Fin 4) :
    derivative A (fun y => derivative A φ y j) x i-
      derivative A (fun y => derivative A φ y i) x j=⁅curvature A x i j,φ x⁆ := by
  have hd (k : Fin 4) : DifferentiableAt ℝ
      (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 4) ℝ k)) x :=
    ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hb (k : Fin 4) : DifferentiableAt ℝ (fun y => ⁅A y k,φ y⁆) x :=
    (bracket_smoothAt (hA k) hφ).differentiableAt (by simp)
  unfold derivative
  rw [fderiv_fun_add (hd j) (hb j),fderiv_fun_add (hd i) (hb i)]
  simp only [add_apply]
  rw [CoordinateBianchi.directional_commutator ((hA j).differentiableAt (by simp))
      (hφ.differentiableAt (by simp)),
    CoordinateBianchi.directional_commutator ((hA i).differentiableAt (by simp))
      (hφ.differentiableAt (by simp)),
    directional_commute_at hφ (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)]
  simp only [curvature,derivativeArray,Ring.lie_def]
  noncomm_ring

theorem curvature_smoothAt (A : MatrixConnection rank) {x : EuclideanFour}
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x) (i j : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => curvature A y i j) x :=
  (((hA j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).sub
    (((hA i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const) |>.add
      (bracket_smoothAt (hA i) (hA j))

theorem covariant_neg (A : MatrixConnection rank) (φ : EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) (i : Fin 4) :
    derivative A (fun y => -φ y) x i= -derivative A φ x i := by
  unfold derivative
  rw [show (fun y => -φ y)= -φ from rfl,fderiv_neg]
  simp only [neg_apply,Pi.neg_apply,Ring.lie_def,mul_neg,neg_mul,sub_neg_eq_add,neg_add]
  abel

theorem covariant_germ {φ ψ : EuclideanFour → MatrixFiber rank} {x : EuclideanFour}
    (A : MatrixConnection rank) (he : φ =ᶠ[𝓝 x] ψ) (i : Fin 4) :
    derivative A φ x i=derivative A ψ x i := by
  unfold derivative
  rw [he.fderiv_eq (𝕜 := ℝ),he.eq_of_nhds]

theorem symmetric_bracket_sum_zero {J : Type*} [Fintype J]
    (β : J → J → ℝ) (hβ : ∀ i j,β i j=β j i) (F : J → MatrixFiber rank) :
    (∑ i : J,∑ j : J,β i j • ⁅F i,F j⁆)=0 := by
  let S : MatrixFiber rank := ∑ i : J,∑ j : J,β i j • ⁅F i,F j⁆
  have he : S= -S := by
    calc
      _ = ∑ i : J,∑ j : J,β j i • ⁅F j,F i⁆ := Finset.sum_comm
      _ = ∑ i : J,∑ j : J,-(β i j • ⁅F i,F j⁆) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hβ j i,show ⁅F j,F i⁆ = -⁅F i,F j⁆ by
          simp only [Ring.lie_def]
          abel,smul_neg]
      _ = -S := by simp only [S,Finset.sum_neg_distrib]
  have hs : (2 : ℝ) • S=0 := by
    rw [two_smul]
    exact (congrArg (fun q : MatrixFiber rank => q+S) he).trans (neg_add_cancel S)
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

def fluxDivergence (A : MatrixConnection rank)
    (W : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) (x : EuclideanFour) (l : Fin 4) : MatrixFiber rank :=
  ∑ n : Fin 4,derivative A (fun y => W y n l) x n

def doubleDivergence (A : MatrixConnection rank)
    (W : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) (x : EuclideanFour) : MatrixFiber rank :=
  ∑ l : Fin 4,derivative A (fun y => fluxDivergence A W y l) x l

theorem doubleDivergence_expand (A : MatrixConnection rank)
    (W : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hW : ∀ n l,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => W y n l) x) :
    doubleDivergence A W x=∑ l : Fin 4,∑ n : Fin 4,
      derivative A (fun y => derivative A (fun z => W z n l) y n) x l := by
  apply Finset.sum_congr rfl
  intro l _
  exact NodeIntrinsicCurvatureDerivative.covDerivative_sum A _ x
    (fun n => (covariant_smoothAt A hA (fun y => W y n l) (hW n l) n).differentiableAt (by simp)) l

theorem doubleDivergence_reaction (A : MatrixConnection rank)
    (W : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hW : ∀ n l,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => W y n l) x)
    (hskew : ∀ y n l,W y n l= -W y l n) :
    (2 : ℝ) • doubleDivergence A W x=
      ∑ l : Fin 4,∑ n : Fin 4,⁅curvature A x l n,W x n l⁆ := by
  let S : MatrixFiber rank := ∑ l : Fin 4,∑ n : Fin 4,
    derivative A (fun y => derivative A (fun z => W z n l) y n) x l
  let R : MatrixFiber rank := ∑ l : Fin 4,∑ n : Fin 4,
    derivative A (fun y => derivative A (fun z => W z n l) y l) x n
  have hr : S= -R := by
    calc
      _ = ∑ l : Fin 4,∑ n : Fin 4,
          derivative A (fun y => derivative A (fun z => W z l n) y l) x n := Finset.sum_comm
      _ = ∑ l : Fin 4,∑ n : Fin 4,
          -(derivative A (fun y => derivative A (fun z => W z n l) y l) x n) := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro n _
        rw [show (fun z => W z l n)=(fun z => -W z n l) from funext (fun z => hskew z l n)]
        simp only [covariant_neg]
      _ = -R := by simp only [R,Finset.sum_neg_distrib]
  have hc : S-R=∑ l : Fin 4,∑ n : Fin 4,⁅curvature A x l n,W x n l⁆ := by
    simp only [S,R,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro n _
    exact covariant_commute_at A hA (fun y => W y n l) (hW n l) l n
  have hr' : R= -S := by rw [hr,neg_neg]
  rw [doubleDivergence_expand A W hA hW,two_smul]
  change S+S=_
  rw [hr',sub_neg_eq_add] at hc
  exact hc

def oneDerivative (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) (n j : Fin 4) : MatrixFiber rank :=
  derivative A (fun y => Q y j) x n-
    ∑ a : Fin 4,MetricChristoffelCurvature.christoffel g x a n j • Q x a

def oneCodifferential (g : MetricChristoffelCurvature.MetricField) (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) : MatrixFiber rank :=
  -∑ n : Fin 4,∑ j : Fin 4,(g x)⁻¹ n j • oneDerivative g A Q x n j

def oneCoefficientVariation (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat) (n j l : Fin 4) : ℝ :=
  (ρ*Matrix.trace (Γ n))*H j l+ρ*inverseVariation H Γ n j l

theorem oneCoefficientVariation_explicit (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat) (n j l : Fin 4) :
    oneCoefficientVariation ρ H Γ n j l=
      ρ*∑ a : Fin 4,(Γ n a a*H j l-H j a*Γ n l a-Γ n j a*H a l) := by
  unfold oneCoefficientVariation
  calc
    _ = ρ*(Matrix.trace (Γ n)*H j l+inverseVariation H Γ n j l) := by ring
    _ = _ := by
      congr 1
      simp only [inverseVariation_explicit,Matrix.trace,Matrix.diag,Finset.sum_mul]
      simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring

theorem oneCoefficientVariation_divergence (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (j : Fin 4) :
    (∑ n : Fin 4,oneCoefficientVariation ρ H Γ n j n)=
      -ρ*∑ n : Fin 4,∑ a : Fin 4,Γ n j a*H a n := by
  have hc : (∑ n : Fin 4,∑ a : Fin 4,Γ n a a*H j n)=
      ∑ n : Fin 4,∑ a : Fin 4,H j a*Γ n n a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro a _
    rw [hΓ a n n]
    ring
  simp only [oneCoefficientVariation_explicit,←Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,neg_mul]
  rw [hc]
  ring

theorem oneFlux_lower_contract (ρ : ℝ) (H : Mat) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (Q : Fin 4 → MatrixFiber rank) :
    (∑ n : Fin 4,∑ j : Fin 4,oneCoefficientVariation ρ H Γ n j n • Q j)=
      -(∑ n : Fin 4,∑ j : Fin 4,(ρ*H j n) • (∑ a : Fin 4,Γ n a j • Q a)) := by
  calc
    _ = ∑ j : Fin 4,(∑ n : Fin 4,oneCoefficientVariation ρ H Γ n j n) • Q j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = -(∑ j : Fin 4,∑ n : Fin 4,∑ a : Fin 4,(ρ*(Γ n j a*H a n)) • Q j) := by
      simp only [oneCoefficientVariation_divergence ρ H Γ hΓ,Finset.mul_sum,
        Finset.sum_smul,neg_mul,neg_smul,Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      rw [sum_first_last_three]
      simp only [Finset.smul_sum,smul_smul]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      ring

theorem oneFlux_algebra (ρ : ℝ) (H : Mat) (hH : ∀ n j,H n j=H j n) (Γ : Fin 4 → Mat)
    (hΓ : ∀ n a b,Γ n a b=Γ b a n) (Q : Fin 4 → MatrixFiber rank)
    (C : Fin 4 → Fin 4 → MatrixFiber rank) :
    (∑ n : Fin 4,∑ j : Fin 4,(oneCoefficientVariation ρ H Γ n j n • Q j+(ρ*H j n) • C j n))=
      ρ • (∑ n : Fin 4,∑ j : Fin 4,H n j • (C j n-∑ a : Fin 4,Γ n a j • Q a)) := by
  have he : ρ • (∑ n : Fin 4,∑ j : Fin 4,H n j • (C j n-∑ a : Fin 4,Γ n a j • Q a))=
      ∑ n : Fin 4,∑ j : Fin 4,(ρ*H j n) • (C j n-∑ a : Fin 4,Γ n a j • Q a) := by
    simp only [Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro j _
    rw [hH n j]
  rw [he]
  simp only [Finset.sum_add_distrib]
  rw [oneFlux_lower_contract ρ H Γ hΓ Q]
  simp only [smul_sub,Finset.sum_sub_distrib]
  abel

section Manifold
open Bundle Manifold Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  (p : M)

def metricFluxTensor (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (n l : Fin 4) : MatrixFiber rank :=
  ∑ i : Fin 4,∑ k : Fin 4,MetricCurvatureFluxCoefficients.coefficient p i k n l x • T x i k

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem metricFluxTensor_skew (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (hT : ∀ x i k,T x i k= -T x k i) (x : EuclideanFour) (n l : Fin 4) :
    metricFluxTensor p T x n l= -metricFluxTensor p T x l n := by
  simpa only [metricFluxTensor,MetricFluxAlgebra.flux,Fintype.sum_prod_type] using
    MetricFluxAlgebra.flux_skew
      (fun i k a b => MetricCurvatureFluxCoefficients.coefficient p i k a b x) (T x)
      (fun i k a b => MetricCurvatureFluxCoefficients.pair_swap p i k a b x) (hT x) l n

theorem metricFluxTensor_smoothAt (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (hT : ∀ i k,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => T y i k) x) (n l : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => metricFluxTensor p T y n l) x :=
  ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun k _ =>
    ((MetricCurvatureFluxCoefficients.smooth p i k n l).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).smul (hT i k)))

theorem metricFluxTensor_divergence (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (hT : ∀ i k,DifferentiableAt ℝ (fun y => T y i k) x) (l : Fin 4) :
    fluxDivergence A (metricFluxTensor p T) x l=
      ∑ n : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
        (MetricCurvatureFluxCoefficients.derivative p i k n l n x • T x i k+
          MetricCurvatureFluxCoefficients.coefficient p i k n l x • derivative A (fun y => T y i k) x n) := by
  have hc (i k n : Fin 4) : DifferentiableAt ℝ
      (MetricCurvatureFluxCoefficients.coefficient p i k n l) x :=
    ((MetricCurvatureFluxCoefficients.smooth p i k n l).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).differentiableAt (by simp)
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = ∑ i : Fin 4,derivative A (fun y => ∑ k : Fin 4,
        MetricCurvatureFluxCoefficients.coefficient p i k n l y • T y i k) x n :=
      NodeIntrinsicCurvatureDerivative.covDerivative_sum A _ x
        (fun i => DifferentiableAt.fun_sum (fun k _ => (hc i k n).smul (hT i k))) n
    _ = ∑ i : Fin 4,∑ k : Fin 4,derivative A
        (fun y => MetricCurvatureFluxCoefficients.coefficient p i k n l y • T y i k) x n :=
      Finset.sum_congr rfl (fun i _ => NodeIntrinsicCurvatureDerivative.covDerivative_sum A _ x
        (fun k => (hc i k n).smul (hT i k)) n)
    _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
      NodeIntrinsicCurvatureDerivative.covDerivative_smul A _ _ x (hc i k n) (hT i k) n))

theorem metricFluxTensor_divergence_eq_codifferential (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (hT : ∀ i k,DifferentiableAt ℝ (fun y => T y i k) x)
    (hskew : ∀ i k,T x i k= -T x k i) (l : Fin 4) :
    fluxDivergence A (metricFluxTensor p T) x l=
      -(ChartMetricGram.density (metric p) x) •
        (∑ j : Fin 4,(metric p x)⁻¹ j l • codifferential (metric p) A T x j) :=
  (metricFluxTensor_divergence p A T hx hT l).trans
    (pointwise_flux_eq_codifferential p A T hx hskew l)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem curvature_flux_reaction_zero (A : MatrixConnection rank)
    {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target) :
    (∑ l : Fin 4,∑ n : Fin 4,⁅curvature A x l n,
      metricFluxTensor p (fun y i k => curvature A y i k) x n l⁆)=0 := by
  let β : (Fin 4×Fin 4) → (Fin 4×Fin 4) → ℝ := fun z w =>
    MetricCurvatureFluxCoefficients.coefficient p w.1 w.2 z.2 z.1 x
  have hβ (z w : Fin 4×Fin 4) : β z w=β w z :=
    (MetricCurvatureFluxCoefficients.transpose_pairs p hx w.1 w.2 z.2 z.1).trans
      (MetricCurvatureFluxCoefficients.pair_swap p z.2 z.1 w.1 w.2 x)
  have h := symmetric_bracket_sum_zero β hβ (fun z => curvature A x z.1 z.2)
  simpa only [β,Fintype.sum_prod_type,metricFluxTensor,Ring.lie_def,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,
    Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub] using h

theorem curvature_doubleDivergence_zero (A : MatrixConnection rank)
    {x : EuclideanFour} (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x) :
    doubleDivergence A (metricFluxTensor p (fun y i k => curvature A y i k)) x=0 := by
  have h := doubleDivergence_reaction A (metricFluxTensor p (fun y i k => curvature A y i k)) hA
    (metricFluxTensor_smoothAt p _ hx (curvature_smoothAt A hA))
    (metricFluxTensor_skew p _ (fun y i k => CoordinateCurvature.curvature_skew A y k i))
  rw [curvature_flux_reaction_zero p A hx] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

def weightedOne (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (l : Fin 4) : MatrixFiber rank :=
  ∑ j : Fin 4,SmoothMetricFluxCoefficients.coefficient p l j x • Q x j

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem weightedOne_eq (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (l : Fin 4) : weightedOne p Q x l=
      ChartMetricGram.density (metric p) x • (∑ j : Fin 4,(metric p x)⁻¹ j l • Q x j) := by
  simp only [weightedOne,SmoothMetricFluxCoefficients.coefficient,Finset.smul_sum,smul_smul]

theorem actual_oneCoefficient_derivative {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) (n l j : Fin 4) :
    testDerivative (SmoothMetricFluxCoefficients.coefficient p l j) x n=
      oneCoefficientVariation (ChartMetricGram.density (metric p) x) ((metric p x)⁻¹)
        (gammaMatrix (metric p) x) n j l := by
  have hρ := density_line_hasDerivAt (metric p) (MetricTensorCovariantCommutation.metric_symmetric p)
    (actual_metric_differentiable p hx) (metric_posDef p hx).det_pos n
  have hI := line_hasDerivAt (actual_inverse_differentiable p hx j l)
    (EuclideanSpace.basisFun (Fin 4) ℝ n)
  rw [actual_inverse_variation p hx] at hI
  have hp := hρ.mul hI
  simp only [zero_smul,add_zero] at hp
  have hc : DifferentiableAt ℝ (SmoothMetricFluxCoefficients.coefficient p l j) x :=
    ((SmoothMetricFluxCoefficients.coefficient_smooth p l j).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).differentiableAt (by simp)
  have he := (line_hasDerivAt hc (EuclideanSpace.basisFun (Fin 4) ℝ n)).unique hp
  unfold testDerivative
  simpa only [EuclideanSpace.basisFun_apply,oneCoefficientVariation] using he

theorem weightedOne_divergence (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hQ : ∀ j,DifferentiableAt ℝ (fun y => Q y j) x) :
    (∑ n : Fin 4,derivative A (fun y => weightedOne p Q y n) x n)=
      -(ChartMetricGram.density (metric p) x) • oneCodifferential (metric p) A Q x := by
  have hc (n j : Fin 4) : DifferentiableAt ℝ (SmoothMetricFluxCoefficients.coefficient p n j) x :=
    ((SmoothMetricFluxCoefficients.coefficient_smooth p n j).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).differentiableAt (by simp)
  calc
    _ = ∑ n : Fin 4,∑ j : Fin 4,
        (oneCoefficientVariation (ChartMetricGram.density (metric p) x) ((metric p x)⁻¹)
          (gammaMatrix (metric p) x) n j n • Q x j+
          (ChartMetricGram.density (metric p) x*(metric p x)⁻¹ j n) • derivative A (fun y => Q y j) x n) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [show (fun y => weightedOne p Q y n)=(fun y => ∑ j : Fin 4,
        SmoothMetricFluxCoefficients.coefficient p n j y • Q y j) from rfl]
      rw [NodeIntrinsicCurvatureDerivative.covDerivative_sum A
        (fun j y => SmoothMetricFluxCoefficients.coefficient p n j y • Q y j) x
        (fun j => (hc n j).smul (hQ j)) n]
      apply Finset.sum_congr rfl
      intro j _
      rw [NodeIntrinsicCurvatureDerivative.covDerivative_smul A _ _ x (hc n j) (hQ j) n,
        actual_oneCoefficient_derivative p hx]
      rfl
    _ = ChartMetricGram.density (metric p) x •
        (∑ n : Fin 4,∑ j : Fin 4,(metric p x)⁻¹ n j •
          (derivative A (fun y => Q y j) x n-
            ∑ a : Fin 4,MetricChristoffelCurvature.christoffel (metric p) x a n j • Q x a)) :=
      oneFlux_algebra _ _ (MetricOneFormFluxCoefficients.inverse_symmetric p hx)
        (gammaMatrix (metric p) x) (actual_gamma_sym p x) (Q x)
        (fun j n => derivative A (fun y => Q y j) x n)
    _ = _ := by simp only [oneCodifferential,oneDerivative,smul_neg,neg_smul,neg_neg]

theorem tensorDerivative_smoothAt (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hT : ∀ i k,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => T y i k) x) (n i k : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => tensorDerivative (metric p) A T y n i k) x :=
  ((covariant_smoothAt A hA (fun y => T y i k) (hT i k) n).sub
    (ContDiffAt.sum (fun a _ => ((NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) a n i).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).smul (hT a k)))).sub
    (ContDiffAt.sum (fun a _ => ((NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) a n k).contDiffAt
      ((chartAt EuclideanFour p).open_target.mem_nhds hx)).smul (hT i a)))

theorem codifferential_smoothAt (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hT : ∀ i k,ContDiffAt ℝ (⊤ : ℕ∞) (fun y => T y i k) x) (j : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => codifferential (metric p) A T y j) x :=
  ContDiffAt.neg (ContDiffAt.sum (fun n _ => ContDiffAt.sum (fun i _ =>
    ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _y hy => (metric_posDef p hy).det_pos.ne') n i).contDiffAt
        ((chartAt EuclideanFour p).open_target.mem_nhds hx)).smul
      (tensorDerivative_smoothAt p A T hx hA hT n i j))))

theorem doubleDivergence_eq_doubleCodifferential (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    {U : Set EuclideanFour} (hU : IsOpen U) (hTarget : U⊆(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    (hT : ∀ i k,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T y i k) U)
    (hskew : ∀ y i k,T y i k= -T y k i) {x : EuclideanFour} (hx : x∈U) :
    doubleDivergence A (metricFluxTensor p T) x=
      ChartMetricGram.density (metric p) x •
        oneCodifferential (metric p) A (fun y j => codifferential (metric p) A T y j) x := by
  let Q : EuclideanFour → Fin 4 → MatrixFiber rank := fun y j => codifferential (metric p) A T y j
  have hQ (j : Fin 4) : DifferentiableAt ℝ (fun y => Q y j) x :=
    (codifferential_smoothAt p A T (hTarget hx)
      (fun i => (hA i).contDiffAt (hU.mem_nhds hx))
      (fun i k => (hT i k).contDiffAt (hU.mem_nhds hx)) j).differentiableAt (by simp)
  have he (l : Fin 4) : (fun y => fluxDivergence A (metricFluxTensor p T) y l)=ᶠ[𝓝 x]
      fun y => -weightedOne p Q y l := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hv := metricFluxTensor_divergence_eq_codifferential p A T (hTarget hy)
      (fun i k => ((hT i k).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) (hskew y) l
    simpa only [Q,weightedOne_eq,neg_smul] using hv
  calc
    _ = ∑ l : Fin 4,-derivative A (fun y => weightedOne p Q y l) x l :=
      Finset.sum_congr rfl (fun l _ => (covariant_germ A (he l) l).trans (covariant_neg A _ x l))
    _ = -(∑ l : Fin 4,derivative A (fun y => weightedOne p Q y l) x l) := by
      simp only [Finset.sum_neg_distrib]
    _ = _ := by
      rw [weightedOne_divergence p A Q (hTarget hx) hQ,neg_smul,neg_neg]

/-- The nonzero reaction for an arbitrary skew adjoint-valued two-tensor
is kept. The next theorem specializes to the curvature itself. -/
theorem doubleCodifferential_reaction (A : MatrixConnection rank)
    (T : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    {U : Set EuclideanFour} (hU : IsOpen U) (hTarget : U⊆(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    (hT : ∀ i k,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T y i k) U)
    (hskew : ∀ y i k,T y i k= -T y k i) {x : EuclideanFour} (hx : x∈U) :
    (2*ChartMetricGram.density (metric p) x) •
      oneCodifferential (metric p) A (fun y j => codifferential (metric p) A T y j) x=
        ∑ l : Fin 4,∑ n : Fin 4,⁅curvature A x l n,metricFluxTensor p T x n l⁆ := by
  have h := doubleDivergence_reaction A (metricFluxTensor p T)
    (fun i => (hA i).contDiffAt (hU.mem_nhds hx))
    (metricFluxTensor_smoothAt p T (hTarget hx) (fun i k => (hT i k).contDiffAt (hU.mem_nhds hx)))
    (metricFluxTensor_skew p T hskew)
  rw [doubleDivergence_eq_doubleCodifferential p A T hU hTarget hA hT hskew hx,smul_smul] at h
  exact h

theorem curvature_noether (A : MatrixConnection rank)
    {U : Set EuclideanFour} (hU : IsOpen U) (hTarget : U⊆(chartAt EuclideanFour p).target)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    {x : EuclideanFour} (hx : x∈U) :
    oneCodifferential (metric p) A (fun y j => curvatureCodifferential (metric p) A y j) x=0 := by
  have hF (i k : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => curvature A y i k) U := by
    intro y hy
    exact (curvature_smoothAt A (fun j => (hA j).contDiffAt (hU.mem_nhds hy)) i k).contDiffWithinAt
  have h := doubleCodifferential_reaction p A (fun y i k => curvature A y i k)
    hU hTarget hA hF (fun y i k => CoordinateCurvature.curvature_skew A y k i) hx
  rw [curvature_flux_reaction_zero p A (hTarget hx)] at h
  have hp : 0<2*ChartMetricGram.density (metric p) x :=
    mul_pos (by norm_num) (ChartMetricGram.density_pos (metric_posDef p (hTarget hx)))
  exact (smul_eq_zero.mp h).resolve_left hp.ne'

end Manifold

end
end YangMillsUniqueness.Geometry.MetricCurvatureNoether
