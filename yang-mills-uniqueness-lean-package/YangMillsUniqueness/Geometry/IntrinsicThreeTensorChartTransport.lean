import YangMillsUniqueness.Geometry.NodeIntrinsicCurvatureDerivative
import YangMillsUniqueness.Geometry.ChristoffelHessianCancellation
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureChartCritical
import YangMillsUniqueness.Geometry.GeometricCovariantCurvatureOverlap
import YangMillsUniqueness.Gauge.CoulombNodeRotation
import YangMillsUniqueness.Gauge.MeasurableMatrixConjugation
import YangMillsUniqueness.Geometry.BundleCotangentMetric

/-! Actual three-covector transport after BOTH curvature-slot Christoffel
corrections. The identities retain both differentiated Jacobians and use
the actual metric Christoffel transformation law. -/
namespace YangMillsUniqueness.Geometry.IntrinsicThreeTensorChartTransport
noncomputable section
open MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}
abbrev Three (rank : ℕ) := Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank

def pullThree (J : Jacobian) (C : Three rank) (k i j : Fin 4) : MatrixFiber rank :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,(J k a*J i b*J j c) • C a b c

def gammaFirst (Γ : Hessian) (F : TensorFiber rank) (k i j : Fin 4) : MatrixFiber rank :=
  ∑ l : Fin 4,Γ l k i • F l j
def gammaSecond (Γ : Hessian) (F : TensorFiber rank) (k i j : Fin 4) : MatrixFiber rank :=
  ∑ l : Fin 4,Γ l k j • F i l
def gammaTwo (Γ : Hessian) (F : TensorFiber rank) (k i j : Fin 4) : MatrixFiber rank :=
  gammaFirst Γ F k i j+gammaSecond Γ F k i j

def lowerFirst (H : Hessian) (J : Jacobian) (F : TensorFiber rank) (k i j : Fin 4) : MatrixFiber rank :=
  ∑ a : Fin 4,∑ b : Fin 4,(H i k a*J j b) • F a b
def lowerSecond (H : Hessian) (J : Jacobian) (F : TensorFiber rank) (k i j : Fin 4) : MatrixFiber rank :=
  ∑ a : Fin 4,∑ b : Fin 4,(J i a*H j k b) • F a b
def lowerTwo (H : Hessian) (J : Jacobian) (F : TensorFiber rank) (k i j : Fin 4) : MatrixFiber rank :=
  lowerFirst H J F k i j+lowerSecond H J F k i j

def column (F : TensorFiber rank) (b : Fin 4) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun a : Fin 4 => F a b)

theorem sum_reverse {V : Type*} [AddCommMonoid V] (f : Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,f a b c)=∑ c : Fin 4,∑ b : Fin 4,∑ a : Fin 4,f a b c := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : Fin 4,∑ c : Fin 4,∑ a : Fin 4,f a b c :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem principal_column (J : Jacobian) (F : TensorFiber rank) (i j : Fin 4) :
    principal J F i j=∑ b : Fin 4,J j b • (∑ a : Fin 4,J i a • F a b) := by
  simp only [principal_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_congr rfl (fun a _ => by rw [mul_comm])

variable (L : Domain →L[ℝ] Domain) (H P Q : Hessian)
local notation "J" => (fun i a => (L (EuclideanSpace.single i 1)) a)

theorem gammaFirst_transport
    (hΓ : ∀ a i b,(∑ k : Fin 4,P k i a*J k b)=H a i b+
      ∑ c : Fin 4,∑ d : Fin 4,J a c*J i d*Q b d c)
    (F : TensorFiber rank) (k i j : Fin 4) :
    gammaFirst P (principal J F) k i j=
      lowerFirst H J F k i j+pullThree J (gammaFirst Q F) k i j := by
  have hg (b : Fin 4) := congrArg (fun D : TensorFiber rank => D i k)
    (ChristoffelHessianCancellation.gamma_action L H P Q hΓ (column F b))
  have hstart : gammaFirst P (principal J F) k i j=
      ∑ b : Fin 4,J j b • ChristoffelHessianCancellation.gamma P
        (NonlinearChartDifferential.action L (column F b)) i k := by
    simp only [gammaFirst,principal_column,ChristoffelHessianCancellation.gamma,lower_apply,
      NonlinearChartDifferential.action_apply,column,PiLp.toLp_apply,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    ring
  have hlower : (∑ b : Fin 4,J j b • lower H (column F b) i k)=lowerFirst H J F k i j := by
    simp only [lower_apply,column,PiLp.toLp_apply,Finset.smul_sum,smul_smul,lowerFirst]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl (fun b _ => by rw [mul_comm])
  have hprincipal : (∑ b : Fin 4,J j b • principal J
      (ChristoffelHessianCancellation.gamma Q (column F b)) i k)=pullThree J (gammaFirst Q F) k i j := by
    simp only [principal_apply,Finset.smul_sum,smul_smul,pullThree]
    rw [sum_reverse]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    have he : J j b*(J i c*J k d)=J k d*J i c*J j b := by ring
    rw [he]
    rfl
  rw [hstart]
  simp_rw [hg]
  simp only [PiLp.add_apply,smul_add,Finset.sum_add_distrib]
  rw [hlower,hprincipal]

theorem transpose_principal (J₀ : Jacobian) (F : TensorFiber rank) :
    principal J₀ (WithLp.toLp 2 (fun a : Fin 4 => WithLp.toLp 2 (fun b : Fin 4 => F b a)))=
      WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => principal J₀ F j i)) := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  simp only [principal_apply,PiLp.toLp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [mul_comm]))

theorem gammaSecond_transport
    (hΓ : ∀ a i b,(∑ k : Fin 4,P k i a*J k b)=H a i b+
      ∑ c : Fin 4,∑ d : Fin 4,J a c*J i d*Q b d c)
    (F : TensorFiber rank) (k i j : Fin 4) :
    gammaSecond P (principal J F) k i j=
      lowerSecond H J F k i j+pullThree J (gammaSecond Q F) k i j := by
  let Ft : TensorFiber rank := WithLp.toLp 2 (fun a : Fin 4 => WithLp.toLp 2 (fun b : Fin 4 => F b a))
  have he := gammaFirst_transport L H P Q hΓ Ft k j i
  rw [transpose_principal] at he
  change gammaSecond P (principal J F) k i j=lowerFirst H J Ft k j i+
    pullThree J (gammaFirst Q Ft) k j i at he
  rw [he]
  congr 1
  · simp only [lowerFirst,lowerSecond,Ft,PiLp.toLp_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [mul_comm]))
  · simp only [pullThree,gammaFirst,gammaSecond,Ft,PiLp.toLp_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => by congr 1; ring))

theorem gammaTwo_transport
    (hΓ : ∀ a i b,(∑ k : Fin 4,P k i a*J k b)=H a i b+
      ∑ c : Fin 4,∑ d : Fin 4,J a c*J i d*Q b d c)
    (F : TensorFiber rank) (k i j : Fin 4) :
    gammaTwo P (principal J F) k i j=
      lowerTwo H J F k i j+pullThree J (gammaTwo Q F) k i j := by
  rw [gammaTwo,gammaFirst_transport L H P Q hΓ,gammaSecond_transport L H P Q hΓ]
  simp only [lowerTwo,pullThree,gammaTwo,smul_add,Finset.sum_add_distrib]
  abel

theorem principal_three_reorder (J₀ : Jacobian) (C : Three rank) (k i j : Fin 4) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ m : Fin 4,(J₀ i a*J₀ j b*J₀ k m) • C m a b)=pullThree J₀ C k i j := by
  rw [sum_reverse]
  unfold pullThree
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl (fun b _ => by congr 1; ring)

theorem chart_expression (H₀ : Hessian) (J₀ : Jacobian) (F : TensorFiber rank) (C : Three rank) (k i j : Fin 4) :
    (∑ a : Fin 4,∑ b : Fin 4,((H₀ i k a*J₀ j b+J₀ i a*H₀ j k b) • F a b+
      ∑ m : Fin 4,(J₀ i a*J₀ j b*J₀ k m) • C m a b))=
      lowerTwo H₀ J₀ F k i j+pullThree J₀ C k i j := by
  simp only [add_smul,Finset.sum_add_distrib,lowerTwo,lowerFirst,lowerSecond]
  rw [principal_three_reorder]

theorem corrected_transport
    (hΓ : ∀ a i b,(∑ k : Fin 4,P k i a*J k b)=H a i b+
      ∑ c : Fin 4,∑ d : Fin 4,J a c*J i d*Q b d c)
    (F : TensorFiber rank) (C : Three rank) (k i j : Fin 4) :
    (lowerTwo H J F k i j+pullThree J C k i j)-gammaTwo P (principal J F) k i j=
      pullThree J (fun a b c => C a b c-gammaTwo Q F a b c) k i j := by
  rw [gammaTwo_transport L H P Q hΓ]
  simp only [pullThree,smul_sub,Finset.sum_sub_distrib]
  abel

theorem gammaTwo_conjugate (Γ : Hessian) (Q : MatrixFiber rank) (F : TensorFiber rank) (k i j : Fin 4) :
    gammaTwo Γ (TensorCurvatureTransfer.action Q F) k i j=
      CoulombNodeRotation.conjugationL Q (gammaTwo Γ F k i j) := by
  simp only [gammaTwo,gammaFirst,gammaSecond,map_add,map_sum,map_smul,
    TensorCurvatureTransfer.action_apply,CoulombNodeRotation.conjugationL_apply]

theorem corrected_conjugate (Γ : Hessian) (Q C : MatrixFiber rank) (F : TensorFiber rank) (k i j : Fin 4) :
    CoulombNodeRotation.conjugationL Q C-gammaTwo Γ (TensorCurvatureTransfer.action Q F) k i j=
      CoulombNodeRotation.conjugationL Q (C-gammaTwo Γ F k i j) := by
  rw [gammaTwo_conjugate,map_sub]


/-! A concrete trilinear map on the actual tangent fiber, with all three
inverse metric factors. This is local reconstruction, not global gluing. -/
variable {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
def threeContraction (g : Matrix (Fin 4) (Fin 4) ℝ) (C D : Fin 4 → Fin 4 → Fin 4 → V₀) : ℝ :=
  ∑ k : Fin 4,∑ l : Fin 4,∑ i : Fin 4,∑ a : Fin 4,∑ j : Fin 4,∑ b : Fin 4,
    (g k l*g i a*g j b)*inner ℝ (C k i j) (D l a b)

def conjugationIsometry (Q : MatrixFiber rank) (hQ : Q*MatrixFiber.transpose Q=1) :
    MatrixFiber rank →ₗᵢ[ℝ] MatrixFiber rank where
  toLinearMap := (CoulombNodeRotation.conjugationL Q).toLinearMap
  norm_map' X := MeasurableMatrixConjugation.norm_raw hQ X

theorem inner_conjugate (Q : MatrixFiber rank) (hQ : Q*MatrixFiber.transpose Q=1) (X Y : MatrixFiber rank) :
    inner ℝ (CoulombNodeRotation.conjugationL Q X) (CoulombNodeRotation.conjugationL Q Y)=inner ℝ X Y :=
  (conjugationIsometry Q hQ).inner_map_map X Y

theorem threeContraction_conjugate (g : Matrix (Fin 4) (Fin 4) ℝ) (Q : MatrixFiber rank)
    (hQ : Q*MatrixFiber.transpose Q=1) (C D : Three rank) :
    threeContraction g (fun k i j => CoulombNodeRotation.conjugationL Q (C k i j))
      (fun k i j => CoulombNodeRotation.conjugationL Q (D k i j))=threeContraction g C D := by
  simp only [threeContraction,inner_conjugate Q hQ]

theorem paired_sum_comm {V : Type*} [AddCommMonoid V] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,f a b c d)=
      ∑ c : Fin 4,∑ d : Fin 4,∑ a : Fin 4,∑ b : Fin 4,f a b c d := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (z v : Fin 4×Fin 4) => f z.1 z.2 v.1 v.2))

section MetricReconstruction
open Bundle
variable {B₀ : Type*} [TopologicalSpace B₀] {E : B₀ → Type*}
  [TopologicalSpace (TotalSpace Domain E)] [∀ b,NormedAddCommGroup (E b)]
  [∀ b,InnerProductSpace ℝ (E b)] [∀ b,CompleteSpace (E b)] [FiberBundle Domain E]
  (e₀ : Trivialization Domain (π Domain E)) [e₀.IsLinear ℝ]

def threeTensor (b : B₀) (C : Fin 4 → Fin 4 → Fin 4 → V₀) : E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V₀ :=
  ∑ k : Fin 4,(BundleCotangentMetric.coform e₀ b k).smulRight (BundleCotangentMetric.tensor e₀ b (C k))

omit [∀ b,CompleteSpace (E b)] in
theorem threeTensor_apply (b : B₀) (C : Fin 4 → Fin 4 → Fin 4 → V₀) (u v w : E b) :
    threeTensor e₀ b C u v w=
      BundleCotangentMetric.form e₀ b (fun k => BundleCotangentMetric.tensor e₀ b (C k) v w) u := by
  simp only [threeTensor,sum_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,BundleCotangentMetric.form_apply,BundleCotangentMetric.coform,
    ContinuousLinearMap.comp_apply,PiLp.proj_apply]

omit [∀ b,CompleteSpace (E b)] in
theorem threeTensor_on_frame {b : B₀} (hb : b∈e₀.baseSet) (C : Fin 4 → Fin 4 → Fin 4 → V₀) (k i j : Fin 4) :
    threeTensor e₀ b C (BundleCoordinateGram.frame e₀ b k) (BundleCoordinateGram.frame e₀ b i)
      (BundleCoordinateGram.frame e₀ b j)=C k i j := by
  rw [threeTensor_apply,BundleCotangentMetric.form_on_frame e₀ hb]
  rw [BundleCotangentMetric.tensor_apply,BundleCotangentMetric.form_on_frame e₀ hb,
    BundleCotangentMetric.form_on_frame e₀ hb]

theorem tensorPairing_eq_inverse {b : B₀} (hb : b∈e₀.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E b)) (F H : Fin 4 → Fin 4 → V₀) :
    (∑ a : Fin 4,∑ d : Fin 4,inner ℝ (BundleCotangentMetric.tensor e₀ b F (u a) (u d))
      (BundleCotangentMetric.tensor e₀ b H (u a) (u d)))=
    ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
      ((BundleCoordinateGram.gram e₀ b)⁻¹ i j*(BundleCoordinateGram.gram e₀ b)⁻¹ k l)*inner ℝ (F i k) (H j l) := by
  simp_rw [BundleCotangentMetric.tensor_apply]
  rw [Finset.sum_comm]
  simp_rw [BundleCotangentMetric.hilbertPairing_eq_inverse e₀ hb u]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum,BundleCotangentMetric.hilbertPairing_eq_inverse e₀ hb u]
  simp only [Finset.mul_sum,mul_assoc]

theorem threeTensor_pairing_eq_inverse {b : B₀} (hb : b∈e₀.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E b)) (C D : Fin 4 → Fin 4 → Fin 4 → V₀) :
    (∑ a : Fin 4,∑ d : Fin 4,∑ f : Fin 4,inner ℝ (threeTensor e₀ b C (u a) (u d) (u f))
      (threeTensor e₀ b D (u a) (u d) (u f)))=threeContraction ((BundleCoordinateGram.gram e₀ b)⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) C D := by
  simp_rw [threeTensor_apply]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
  simp_rw [BundleCotangentMetric.hilbertPairing_eq_inverse e₀ hb u]
  rw [paired_sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = (BundleCoordinateGram.gram e₀ b)⁻¹ k l*
      (∑ a : Fin 4,∑ f : Fin 4,inner ℝ
        (BundleCotangentMetric.tensor e₀ b (C k) (u a) (u f))
        (BundleCotangentMetric.tensor e₀ b (D l) (u a) (u f))) := by simp only [Finset.mul_sum]
    _ = _ := by
      rw [tensorPairing_eq_inverse e₀ hb u]
      simp only [Finset.mul_sum,mul_assoc]

omit [∀ b,CompleteSpace (E b)] in
theorem threeTensor_conjugate (b : B₀) (Q : MatrixFiber rank) (C : Three rank) (u v w : E b) :
    threeTensor e₀ b (fun k i j => CoulombNodeRotation.conjugationL Q (C k i j)) u v w=
      CoulombNodeRotation.conjugationL Q (threeTensor e₀ b C u v w) := by
  simp only [threeTensor_apply,BundleCotangentMetric.tensor_apply,BundleCotangentMetric.form_apply,map_sum,map_smul]

end MetricReconstruction

section Manifold
open Bundle Manifold ManifoldTangentMetric ManifoldSobolevChart
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p q : M) (w : Window2)
  (hS : w.chart.source⊆(transition p q).source) (hA : EqOn w.chart (transition p q) w.chart.source)

local instance tangentComplete (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem three_intrinsic (p₀ : M) {x : Domain} (hx : x∈(chartAt Domain p₀).target)
    (u : OrthonormalBasis (Fin 4) ℝ (TangentSpace I ((chartAt Domain p₀).symm x))) (C : Fin 4 → Fin 4 → Fin 4 → V₀) :
    threeContraction ((metric p₀ x)⁻¹) C C=
      ∑ a : Fin 4,∑ d : Fin 4,∑ f : Fin 4,
        ‖threeTensor (trivializationAt Domain (TangentSpace I) p₀) ((chartAt Domain p₀).symm x) C (u a) (u d) (u f)‖^2 := by
  change threeContraction (BundleCoordinateGram.gram
    (trivializationAt Domain (TangentSpace I) p₀) ((chartAt Domain p₀).symm x))⁻¹ C C=_
  rw [←threeTensor_pairing_eq_inverse (trivializationAt Domain (TangentSpace I) p₀)
    ((chartAt Domain p₀).map_target hx) u C C]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro f _
  exact real_inner_self_eq_norm_sq _

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem three_nonneg (p₀ : M) {x : Domain} (hx : x∈(chartAt Domain p₀).target) (C : Fin 4 → Fin 4 → Fin 4 → V₀) :
    0≤threeContraction ((metric p₀ x)⁻¹) C C := by
  rw [three_intrinsic p₀ hx (orthonormalFrame _) C]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

include hS hA in
theorem actual_corrected_transport {y : Domain} (hy : y∈w.chart.source)
    (F : TensorFiber rank) (C : Three rank) (k i j : Fin 4) :
    (lowerTwo (hessian w y) (jacobian w y) F k i j+pullThree (jacobian w y) C k i j)-
      gammaTwo (MetricChristoffelCurvature.christoffel (metric p) y) (principal (jacobian w y) F) k i j=
    pullThree (jacobian w y) (fun a b c => C a b c-
      gammaTwo (MetricChristoffelCurvature.christoffel (metric q) (w.chart y)) F a b c) k i j := by
  apply corrected_transport (fderiv ℝ w.chart y) (hessian w y)
    (MetricChristoffelCurvature.christoffel (metric p) y) (MetricChristoffelCurvature.christoffel (metric q) (w.chart y))
  intro a i b
  have hc := ManifoldChristoffelTransport.christoffel_law p q w hS hA hy i a b
  rw [C2ChartCalculus.hessian_symm w hy i a,Finset.sum_comm] at hc
  simpa only [mul_comm,jacobian] using hc

variable {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hImage : w.toWindow.image⊆ball b r)
local notation "μ" => domainMeasure (ball b r)
local notation "qF" => ConstructedCurvatureGradientFields.value O
local notation "CF" => ConstructedCurvatureGradientFields.covariant O hpositive hr
local notation "hμ" => NonlinearChartSobolev.image_measure_le w.toWindow hImage
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

abbrev Triple := Fin 4×Fin 4×Fin 4
def tripleCoefficient (k i j a c d : Fin 4) (y : Domain) : ℝ :=
  jacobian w y k a*jacobian w y i c*jacobian w y j d

theorem tripleCoefficient_continuous (k i j a c d : Fin 4) :
    ContinuousOn (tripleCoefficient w k i j a c d) w.chart.source :=
  (((jacobian_c1 w k a).continuousOn.mul (jacobian_c1 w i c).continuousOn).mul
    (jacobian_c1 w j d).continuousOn)

def componentPull (v : ℝ≥0∞) [Fact (1≤v)] (hv : v≠(⊤ : ℝ≥0∞)) (k i j : Fin 4) (z : Triple)
    (C : Lp (MatrixFiber rank) v μ) : Lp (MatrixFiber rank) v w.sourceMeasure :=
  CompactScalarGradient.multiply w.toWindow (tripleCoefficient w k i j z.1 z.2.1 z.2.2)
    (tripleCoefficient_continuous w k i j z.1 z.2.1 z.2.2) v
    (NonlinearChartRestriction.pullFrom w.toWindow hμ v hv C)

theorem componentPull_ae (v : ℝ≥0∞) [Fact (1≤v)] (hv : v≠(⊤ : ℝ≥0∞)) (k i j : Fin 4) (z : Triple)
    (C : Lp (MatrixFiber rank) v μ) : componentPull w hImage v hv k i j z C =ᵐ[w.sourceMeasure]
    fun y => tripleCoefficient w k i j z.1 z.2.1 z.2.2 y • C (NonlinearChartMeasure.point w.chart y) := by
  filter_upwards [CompactScalarGradient.multiply_ae w.toWindow (tripleCoefficient w k i j z.1 z.2.1 z.2.2)
      (tripleCoefficient_continuous w k i j z.1 z.2.1 z.2.2) v
      (NonlinearChartRestriction.pullFrom w.toWindow hμ v hv C),
    NonlinearChartRestriction.pullFrom_ae w.toWindow hμ v hv C] with y hm hp
  exact hm.trans (congrArg (fun Z : MatrixFiber rank => tripleCoefficient w k i j z.1 z.2.1 z.2.2 y • Z) hp)

def pullThreeClass (v : ℝ≥0∞) [Fact (1≤v)] (hv : v≠(⊤ : ℝ≥0∞))
    (C : Fin 4 → Fin 4 → Fin 4 → Lp (MatrixFiber rank) v μ) (k i j : Fin 4) :
    Lp (MatrixFiber rank) v w.sourceMeasure := ∑ z : Triple,componentPull w hImage v hv k i j z (C z.1 z.2.1 z.2.2)

theorem pullThreeClass_ae (v : ℝ≥0∞) [Fact (1≤v)] (hv : v≠(⊤ : ℝ≥0∞))
    (C : Fin 4 → Fin 4 → Fin 4 → Lp (MatrixFiber rank) v μ) (k i j : Fin 4) :
    pullThreeClass w hImage v hv C k i j =ᵐ[w.sourceMeasure]
      fun y => pullThree (jacobian w y) (fun a c d => C a c d (NonlinearChartMeasure.point w.chart y)) k i j := by
  filter_upwards [HilbertArrayLp.lp_sum_ae w.sourceMeasure v Finset.univ
      (fun z : Triple => componentPull w hImage v hv k i j z (C z.1 z.2.1 z.2.2)),
    ae_all_iff.mpr (fun z : Triple => componentPull_ae w hImage v hv k i j z (C z.1 z.2.1 z.2.2))] with y hs hp
  dsimp only [pullThreeClass]
  rw [hs]
  simp only [pullThree,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => hp (a,c,d))))

def pullBound (v : ℝ≥0∞) (k i j : Fin 4) (z : Triple) : ℝ :=
  CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow (tripleCoefficient w k i j z.1 z.2.1 z.2.2)*
    NonlinearChartLp.pullBound w.toWindow v

theorem norm_componentPull_le (v : ℝ≥0∞) [Fact (1≤v)] (hv : v≠(⊤ : ℝ≥0∞)) (k i j : Fin 4) (z : Triple)
    (C : Lp (MatrixFiber rank) v μ) : ‖componentPull w hImage v hv k i j z C‖≤pullBound (rank := rank) w v k i j z*‖C‖ := by
  have hm := CompactScalarGradient.norm_multiply_le w.toWindow
    (tripleCoefficient w k i j z.1 z.2.1 z.2.2)
    (tripleCoefficient_continuous w k i j z.1 z.2.1 z.2.2) v
    (NonlinearChartRestriction.pullFrom w.toWindow hμ v hv C)
  have hp := mul_le_mul_of_nonneg_left
    (NonlinearChartRestriction.norm_pullFrom_le w.toWindow hμ v hv C)
    (CompactScalarGradient.bound_nonneg (V := MatrixFiber rank) w.toWindow
      (tripleCoefficient w k i j z.1 z.2.1 z.2.2))
  exact hm.trans (by simpa only [mul_assoc,pullBound] using hp)

theorem norm_pullThreeClass_le (v : ℝ≥0∞) [Fact (1≤v)] (hv : v≠(⊤ : ℝ≥0∞))
    (C : Fin 4 → Fin 4 → Fin 4 → Lp (MatrixFiber rank) v μ) (k i j : Fin 4) :
    ‖pullThreeClass w hImage v hv C k i j‖≤∑ z : Triple,pullBound (rank := rank) w v k i j z*‖C z.1 z.2.1 z.2.2‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun z _ => norm_componentPull_le w hImage v hv k i j z _))

def sourceCurvature (t : ℝ) (x : Domain) : TensorFiber rank :=
  WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => qF i j t x))
def sourceDerivative (t : ℝ) (x : Domain) : Three rank := fun k i j => CF i j t x k
def nativeCorrected (t : ℝ) (x : Domain) (k i j : Fin 4) : MatrixFiber rank :=
  sourceDerivative O hpositive hr t x k i j-
    gammaTwo (MetricChristoffelCurvature.christoffel (metric q) x) (sourceCurvature O t x) k i j

def chartCurvature (t : ℝ) (y : Domain) : TensorFiber rank := WithLp.toLp 2
  (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => ConstructedCurvatureSmoothChart.value O w hSmooth hImage t i j y))
def chartCorrected (t : ℝ) (y : Domain) (k i j : Fin 4) : MatrixFiber rank :=
  ConstructedCurvatureChartCovariant.covariant O hpositive hr w hSmooth hImage t i j y k-
    gammaTwo (MetricChristoffelCurvature.christoffel (metric p) y) (chartCurvature w O hSmooth hImage t y) k i j

theorem chartCurvature_ae (t : ℝ) : chartCurvature w O hSmooth hImage t =ᵐ[w.sourceMeasure]
    fun y => principal (jacobian w y) (sourceCurvature O t (NonlinearChartMeasure.point w.chart y)) := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
    SmoothChartTwoFormH1.values_ae w hSmooth hImage 2 (by norm_num) (ConstructedCompactCurvatureHodge.values O t) i j))] with y hv
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  change ConstructedCurvatureSmoothChart.value O w hSmooth hImage t i j y=_
  dsimp only [ConstructedCurvatureSmoothChart.value]
  rw [hv i j]
  simp only [principal_apply,sourceCurvature,PiLp.toLp_apply,Fintype.sum_prod_type,
    SmoothChartTwoFormCoefficients.coefficient,ConstructedCompactCurvatureHodge.values]

theorem chartDerivative_formula {t : ℝ} (ht : t∈Ioc 0 T) (k i j : Fin 4) :
    (fun y => ConstructedCurvatureChartCovariant.covariant O hpositive hr w hSmooth hImage t i j y k) =ᵐ[w.sourceMeasure]
      fun y => lowerTwo (hessian w y) (jacobian w y) (sourceCurvature O t (NonlinearChartMeasure.point w.chart y)) k i j+
        pullThree (jacobian w y) (sourceDerivative O hpositive hr t (NonlinearChartMeasure.point w.chart y)) k i j := by
  filter_upwards [ConstructedHigherCurvatureChartCritical.critical_ae O hpositive hr w hSmooth hImage ht i j k,
    ConstructedHigherCurvatureChartCritical.critical_explicit O hpositive hr w hSmooth hImage ht i j k] with y hc he
  apply hc.symm.trans
  apply he.trans
  simpa only [sourceCurvature,sourceDerivative,PiLp.toLp_apply,Fintype.sum_prod_type] using
    chart_expression (hessian w y) (jacobian w y) (sourceCurvature O t (NonlinearChartMeasure.point w.chart y))
      (sourceDerivative O hpositive hr t (NonlinearChartMeasure.point w.chart y)) k i j

include hS hA in
theorem chartCorrected_transport_ae {t : ℝ} (ht : t∈Ioc 0 T) (k i j : Fin 4) :
    (fun y => chartCorrected p w O hpositive hr hSmooth hImage t y k i j) =ᵐ[w.sourceMeasure]
      fun y => pullThree (jacobian w y) (nativeCorrected q O hpositive hr t (NonlinearChartMeasure.point w.chart y)) k i j := by
  filter_upwards [chartDerivative_formula w O hpositive hr hSmooth hImage ht k i j,
    chartCurvature_ae w O hSmooth hImage t,ae_restrict_mem w.open_patch.measurableSet] with y hd hF hy
  unfold chartCorrected
  rw [hd,hF]
  have he := actual_corrected_transport p q w hS hA (w.patch_source hy)
    (sourceCurvature O t (NonlinearChartMeasure.point w.chart y))
    (sourceDerivative O hpositive hr t (NonlinearChartMeasure.point w.chart y)) k i j
  rw [←NonlinearChartMeasure.point_eq w.chart (w.patch_source hy)] at he
  exact he

variable (s : IntrinsicMetricPatch.Patch q) (hBU : ball b r⊆s.U)

theorem nativeCorrected_node_ae {t : ℝ} (ht : t∈Ioc 0 T)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ a,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x a))
    (hSource : R.gauged (O.node (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB)
    (k i j : Fin 4) : NodeIntrinsicCurvatureDerivative.firstMetric s hBU
      (O.node (projIcc 0 T hT.le t)) R B hB i j k =ᵐ[μ] fun x => nativeCorrected q O hpositive hr t x k i j := by
  have hc := ConstructedCurvatureGradientFields.covariant_eq_source O hpositive hr ht i j R B hB hSource
  filter_upwards [NodeIntrinsicCurvatureDerivative.firstMetric_ae s hBU
    (O.node (projIcc 0 T hT.le t)) R B hB i j k] with x he
  rw [←hc] at he
  rw [he]
  simp only [nativeCorrected,sourceDerivative,gammaTwo,gammaFirst,gammaSecond,sourceCurvature,PiLp.toLp_apply,
    ConstructedCurvatureGradientFields.value_at O ht,ConstructedPositiveCurvatureRegularity.component]
  abel

include hS hA in
theorem actual_node_transport_ae {t : ℝ} (ht : t∈Ioc 0 T)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ a,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x a))
    (hSource : R.gauged (O.node (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB)
    (k i j : Fin 4) : (fun y => chartCorrected p w O hpositive hr hSmooth hImage t y k i j) =ᵐ[w.sourceMeasure]
    fun y => pullThree (jacobian w y) (fun a c d => NodeIntrinsicCurvatureDerivative.firstMetric s hBU
      (O.node (projIcc 0 T hT.le t)) R B hB c d a (NonlinearChartMeasure.point w.chart y)) k i j := by
  have hn := (NonlinearChartRestriction.quasiFrom w.toWindow hμ).ae
    (ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun c : Fin 4 => ae_all_iff.mpr
      (fun d : Fin 4 => nativeCorrected_node_ae q O hpositive hr s hBU ht R B hB hSource a c d))))
  filter_upwards [chartCorrected_transport_ae p q w hS hA O hpositive hr hSmooth hImage ht k i j,hn] with y hc hn
  rw [hc]
  unfold pullThree
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_congr rfl (fun d _ => congrArg (fun v : MatrixFiber rank =>
    (jacobian w y k a*jacobian w y i c*jacobian w y j d) • v) (hn a c d).symm)

include hS hA in
theorem actual_node_class_ae {t : ℝ} (ht : t∈Ioc 0 T)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ a,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x a))
    (hSource : R.gauged (O.node (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB)
    (k i j : Fin 4) : pullThreeClass w hImage 2 (by norm_num)
      (fun a c d => NodeIntrinsicCurvatureDerivative.firstMetric s hBU (O.node (projIcc 0 T hT.le t)) R B hB c d a) k i j
      =ᵐ[w.sourceMeasure] fun y => chartCorrected p w O hpositive hr hSmooth hImage t y k i j :=
  (pullThreeClass_ae w hImage 2 (by norm_num) _ k i j).trans
    (actual_node_transport_ae p q w hS hA O hpositive hr hSmooth hImage s hBU ht R B hB hSource k i j).symm

include s hBU hS hA in
theorem chartCorrected_memLp {t : ℝ} (ht : t∈Ioc 0 T) (k i j : Fin 4) :
    MemLp (fun y => chartCorrected p w O hpositive hr hSmooth hImage t y k i j) 2 w.sourceMeasure := by
  obtain ⟨R,B,hB,_hLie,hSource⟩ := ConstructedPositiveCurvatureRegularity.node_has_representative O hpositive ht
  exact (Lp.memLp (pullThreeClass w hImage 2 (by norm_num)
    (fun a c d => NodeIntrinsicCurvatureDerivative.firstMetric s hBU (O.node (projIcc 0 T hT.le t)) R B hB c d a) k i j)).ae_eq
    (actual_node_class_ae p q w hS hA O hpositive hr hSmooth hImage s hBU ht R B hB hSource k i j)
include hS hA in
theorem actual_node_four_class_ae {t : ℝ} (ht : t∈Ioc 0 T)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ a,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x a))
    (hSource : R.gauged (O.node (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB)
    (k i j : Fin 4) : pullThreeClass w hImage 4 (by norm_num)
      (fun a c d => NodeIntrinsicCurvatureDerivative.firstMetricFour s hBU
        (O.node (projIcc 0 T hT.le t)) R B hB hSource hr c d a) k i j
      =ᵐ[w.sourceMeasure] fun y => chartCorrected p w O hpositive hr hSmooth hImage t y k i j := by
  have hN := (NonlinearChartRestriction.quasiFrom w.toWindow hμ).ae
    (ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun c : Fin 4 => ae_all_iff.mpr (fun d : Fin 4 =>
      NodeIntrinsicCurvatureDerivative.firstMetricFour_ae s hBU (O.node (projIcc 0 T hT.le t)) R B hB hSource hr c d a))))
  filter_upwards [pullThreeClass_ae w hImage 4 (by norm_num)
      (fun a c d => NodeIntrinsicCurvatureDerivative.firstMetricFour s hBU
        (O.node (projIcc 0 T hT.le t)) R B hB hSource hr c d a) k i j,
    actual_node_transport_ae p q w hS hA O hpositive hr hSmooth hImage s hBU ht R B hB hSource k i j,hN] with y hp ht hN
  rw [hp,ht]
  unfold pullThree
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_congr rfl (fun d _ => congrArg (fun z : MatrixFiber rank =>
    (jacobian w y k a*jacobian w y i c*jacobian w y j d) • z) (hN a c d))

include s hBU hS hA in
theorem chartCorrected_memLp_four {t : ℝ} (ht : t∈Ioc 0 T) (k i j : Fin 4) :
    MemLp (fun y => chartCorrected p w O hpositive hr hSmooth hImage t y k i j) 4 w.sourceMeasure := by
  obtain ⟨R,B,hB,_hLie,hSource⟩ := ConstructedPositiveCurvatureRegularity.node_has_representative O hpositive ht
  exact (Lp.memLp (pullThreeClass w hImage 4 (by norm_num)
    (fun a c d => NodeIntrinsicCurvatureDerivative.firstMetricFour s hBU
      (O.node (projIcc 0 T hT.le t)) R B hB hSource hr c d a) k i j)).ae_eq
    (actual_node_four_class_ae p q w hS hA O hpositive hr hSmooth hImage s hBU ht R B hB hSource k i j)

end Manifold

section PrincipalOverlap
open Bundle Manifold ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  (y : Domain) {bL bR : Domain} {rL rR : ℝ}
  (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
local notation "e" => BundleOverlapBallRefinement.window o y bL bR rL rR d
local notation "wL" => BundleOverlapWeakH1.leftWindow2 e
local notation "wR" => BundleOverlapWeakH1.rightWindow2 e
local notation "hL" => BundleOverlapBallRefinement.left_image o y bL bR rL rR d
local notation "hR" => BundleOverlapBallRefinement.right_image o y bL bR rL rR d
local notation "μ" => domainMeasure (ball y d.radius)
variable
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : GeometricBallTemporalCoulomb.Output G c i hBL u hT PL)
  (V : GeometricBallTemporalCoulomb.Output G c j hBR u hT PR)
  (hpositiveL : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL u t))
  (hpositiveR : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
      (GeometricPhysicalBallPath.connectionPath G c j hBR u t))
  (hrL : 0<rL) (hrR : 0<rR)
local notation "sL" => GeometricCovariantCurvatureOverlap.leftSmooth G c o y d
local notation "sR" => GeometricCovariantCurvatureOverlap.rightSmooth G c o y d

def leftIntrinsic (t : Icc (0 : ℝ) T) (x : Domain) : Three rank :=
  chartCorrected (e).center wL U hpositiveL hrL sL hL t x
def rightIntrinsic (t : Icc (0 : ℝ) T) (x : Domain) : Three rank :=
  chartCorrected (e).center wR V hpositiveR hrR sR hR t x

theorem leftIntrinsic_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ∀ᵐ x ∂μ,∀ k a b : Fin 4,
    leftIntrinsic G c o y d hBL u U hpositiveL hrL t x k a b=
      GeometricCovariantCurvatureOverlap.leftCovariant G c o y d hBL u U hpositiveL hrL t a b x k-
        gammaTwo (MetricChristoffelCurvature.christoffel (metric (e).center) x)
          (GeometricTemporalCurvatureOverlap.leftCurvature G c e hBL hL u U t x) k a b := by
  filter_upwards [ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun b : Fin 4 =>
    GeometricCovariantCurvatureOverlap.leftGraph_value_ae G c o y d hBL u U hpositiveL hrL t ht a b))] with x hv
  have hF : chartCurvature wL U sL hL t x=GeometricTemporalCurvatureOverlap.leftCurvature G c e hBL hL u U t x := by
    apply PiLp.ext
    intro a
    apply PiLp.ext
    intro b
    exact hv a b
  intro k a b
  unfold leftIntrinsic chartCorrected
  rw [hF,←GeometricCovariantCurvatureOverlap.leftCovariant_eq_native G c o y d hBL u U hpositiveL hrL t a b]

theorem rightIntrinsic_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ∀ᵐ x ∂μ,∀ k a b : Fin 4,
    rightIntrinsic G c o y d hBR u V hpositiveR hrR t x k a b=
      GeometricCovariantCurvatureOverlap.rightCovariant G c o y d hBR u V hpositiveR hrR t a b x k-
        gammaTwo (MetricChristoffelCurvature.christoffel (metric (e).center) x)
          (GeometricTemporalCurvatureOverlap.rightCurvature G c e hBR hR u V t x) k a b := by
  filter_upwards [ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun b : Fin 4 =>
    GeometricCovariantCurvatureOverlap.rightGraph_value_ae G c o y d hBR u V hpositiveR hrR t ht a b))] with x hv
  have hF : chartCurvature wR V sR hR t x=GeometricTemporalCurvatureOverlap.rightCurvature G c e hBR hR u V t x := by
    apply PiLp.ext
    intro a
    apply PiLp.ext
    intro b
    exact hv a b
  intro k a b
  unfold rightIntrinsic chartCorrected
  rw [hF,←GeometricCovariantCurvatureOverlap.rightCovariant_eq_native G c o y d hBR u V hpositiveR hrR t a b]

theorem actual_principal_overlap_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ∀ᵐ x ∂μ,∀ k a b : Fin 4,
    rightIntrinsic G c o y d hBR u V hpositiveR hrR t x k a b=
      CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
        (leftIntrinsic G c o y d hBL u U hpositiveL hrL t x k a b) := by
  filter_upwards [leftIntrinsic_ae G c o y d hBL u U hpositiveL hrL t ht,
    rightIntrinsic_ae G c o y d hBR u V hpositiveR hrR t ht,
    ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun b : Fin 4 =>
      GeometricCovariantCurvatureOverlap.covariant_ae G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht a b)),
    GeometricTemporalCurvatureOverlap.curvature_overlap_ae G c e hBL hBR hL hR u U V hrL hrR t] with x hl hr hc hF
  have he : GeometricTemporalCurvatureOverlap.rightCurvature G c e hBR hR u V t x=
      TensorCurvatureTransfer.action (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
        (GeometricTemporalCurvatureOverlap.leftCurvature G c e hBL hL u U t x) := by
    apply PiLp.ext
    intro a
    apply PiLp.ext
    intro b
    exact hF a b
  intro k a b
  rw [hl,hr,hc a b k,he]
  exact corrected_conjugate _ _ _ _ k a b


local instance tangentCompleteOverlap (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

theorem actual_intrinsic_tensor_overlap_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ∀ᵐ x ∂μ,
    ∀ v₁ v₂ v₃ : TangentSpace I ((chartAt Domain (e).center).symm x),
    threeTensor (trivializationAt Domain (TangentSpace I) (e).center) ((chartAt Domain (e).center).symm x)
      (rightIntrinsic G c o y d hBR u V hpositiveR hrR t x) v₁ v₂ v₃=
    CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
      (threeTensor (trivializationAt Domain (TangentSpace I) (e).center) ((chartAt Domain (e).center).symm x)
        (leftIntrinsic G c o y d hBL u U hpositiveL hrL t x) v₁ v₂ v₃) := by
  filter_upwards [actual_principal_overlap_ae G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht] with x hc
  have he : rightIntrinsic G c o y d hBR u V hpositiveR hrR t x=
      fun k i j => CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
        (leftIntrinsic G c o y d hBL u U hpositiveL hrL t x k i j) :=
    funext (fun k => funext (fun i => funext (fun j => hc k i j)))
  intro v₁ v₂ v₃
  rw [he]
  exact threeTensor_conjugate _ _ _ _ _ _ _

theorem actual_metric_contraction_overlap_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ∀ᵐ x ∂μ,
    threeContraction ((metric (e).center x)⁻¹)
      (rightIntrinsic G c o y d hBR u V hpositiveR hrR t x)
      (rightIntrinsic G c o y d hBR u V hpositiveR hrR t x)=
    threeContraction ((metric (e).center x)⁻¹)
      (leftIntrinsic G c o y d hBL u U hpositiveL hrL t x)
      (leftIntrinsic G c o y d hBL u U hpositiveL hrL t x) := by
  filter_upwards [actual_principal_overlap_ae G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht,
    GeometricTemporalCurvatureOverlap.overlap_orthogonal G c e hBL hBR hL hR u U V t] with x hc hQ
  have he : rightIntrinsic G c o y d hBR u V hpositiveR hrR t x=
      fun k i j => CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
        (leftIntrinsic G c o y d hBL u U hpositiveL hrL t x k i j) :=
    funext (fun k => funext (fun i => funext (fun j => hc k i j)))
  rw [he]
  exact threeContraction_conjugate _ _ hQ.1 _ _

end PrincipalOverlap

end
end YangMillsUniqueness.Geometry.IntrinsicThreeTensorChartTransport
