import YangMillsUniqueness.Geometry.IntrinsicThreeTensorChartTransport
import YangMillsUniqueness.Geometry.GeometricRelativeDerivativeNativeTransport
import YangMillsUniqueness.Spatial.CriticalWeakCovariantTransfer
import YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergy

/-! Four-covector transport for the actual metric second derivative.
The index order is n,k,i,j: secondMetric i j k x n. -/
namespace YangMillsUniqueness.Geometry.IntrinsicFourTensorChartTransport
noncomputable section
open MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open IntrinsicThreeTensorChartTransport
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

abbrev Four (rank : ℕ) := Fin 4 → Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank
abbrev FiveIndex := Fin 4×Fin 4×Fin 4×Fin 4×Fin 4

def pullFour (J : Jacobian) (N : Four rank) (n k i j : Fin 4) : MatrixFiber rank :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,
    (J n a*J k b*J i c*J j d) • N a b c d

def gammaFirstThree (Γ : Hessian) (M : Three rank) (n k i j : Fin 4) : MatrixFiber rank :=
  ∑ l : Fin 4,Γ l n k • M l i j
def gammaSecondThree (Γ : Hessian) (M : Three rank) (n k i j : Fin 4) : MatrixFiber rank :=
  ∑ l : Fin 4,Γ l n i • M k l j
def gammaThirdThree (Γ : Hessian) (M : Three rank) (n k i j : Fin 4) : MatrixFiber rank :=
  ∑ l : Fin 4,Γ l n j • M k i l
def gammaThree (Γ : Hessian) (M : Three rank) (n k i j : Fin 4) : MatrixFiber rank :=
  gammaFirstThree Γ M n k i j+gammaSecondThree Γ M n k i j+gammaThirdThree Γ M n k i j

def lowerFirstThree (H : Hessian) (J : Jacobian) (M : Three rank) (n k i j : Fin 4) : MatrixFiber rank :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,(H k n a*J i b*J j c) • M a b c
def lowerSecondThree (H : Hessian) (J : Jacobian) (M : Three rank) (n k i j : Fin 4) : MatrixFiber rank :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,(J k a*H i n b*J j c) • M a b c
def lowerThirdThree (H : Hessian) (J : Jacobian) (M : Three rank) (n k i j : Fin 4) : MatrixFiber rank :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,(J k a*J i b*H j n c) • M a b c
def lowerThree (H : Hessian) (J : Jacobian) (M : Three rank) (n k i j : Fin 4) : MatrixFiber rank :=
  lowerFirstThree H J M n k i j+lowerSecondThree H J M n k i j+lowerThirdThree H J M n k i j

theorem rotate_four {V : Type*} [AddCommMonoid V] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ l : Fin 4,∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,f l a b c)=
      ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ l : Fin 4,f l a b c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_comm

theorem gammaFirst_factor (P : Hessian) (J : Jacobian) (M : Three rank) (n k i j : Fin 4) :
    gammaFirstThree P (pullThree J M) n k i j=
      ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,
        ((∑ l : Fin 4,P l n k*J l a)*J i b*J j c) • M a b c := by
  simp only [gammaFirstThree,pullThree,Finset.smul_sum,smul_smul]
  rw [rotate_four]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [←Finset.sum_smul]
  congr 1
  simp only [Finset.sum_mul,mul_assoc]

theorem pullFour_gammaFirst (J : Jacobian) (Q : Hessian) (M : Three rank) (n k i j : Fin 4) :
    pullFour J (gammaFirstThree Q M) n k i j=
      ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,∑ e : Fin 4,
        (J k d*J n e*Q a e d*J i b*J j c) • M a b c := by
  let E : FiveIndex ≃ FiveIndex := {
    toFun := fun ⟨e,d,b,c,a⟩ => (a,b,c,d,e)
    invFun := fun ⟨a,b,c,d,e⟩ => (e,d,b,c,a)
    left_inv := by rintro ⟨e,d,b,c,a⟩;rfl
    right_inv := by rintro ⟨a,b,c,d,e⟩;rfl }
  have he := Fintype.sum_equiv E
    (fun z : FiveIndex => (J n z.1*J k z.2.1*J i z.2.2.1*J j z.2.2.2.1*Q z.2.2.2.2 z.1 z.2.1) •
      M z.2.2.2.2 z.2.2.1 z.2.2.2.1)
    (fun z : FiveIndex => (J k z.2.2.2.1*J n z.2.2.2.2*Q z.1 z.2.2.2.2 z.2.2.2.1*J i z.2.1*J j z.2.2.1) •
      M z.1 z.2.1 z.2.2.1) (by
        rintro ⟨e,d,b,c,a⟩
        change (J n e*J k d*J i b*J j c*Q a e d) • M a b c=
          (J k d*J n e*Q a e d*J i b*J j c) • M a b c
        congr 1
        ring)
  simpa only [pullFour,gammaFirstThree,Finset.smul_sum,smul_smul,Fintype.sum_prod_type] using he

variable (J : Jacobian) (H P Q : Hessian)
  (hΓ : ∀ a i b,(∑ l : Fin 4,P l i a*J l b)=H a i b+
    ∑ c : Fin 4,∑ d : Fin 4,J a c*J i d*Q b d c)

include hΓ in
theorem gammaFirst_transport (M : Three rank) (n k i j : Fin 4) :
    gammaFirstThree P (pullThree J M) n k i j=
      lowerFirstThree H J M n k i j+pullFour J (gammaFirstThree Q M) n k i j := by
  rw [gammaFirst_factor,pullFour_gammaFirst]
  simp_rw [hΓ]
  simp only [add_mul,add_smul,Finset.sum_add_distrib,lowerFirstThree,
    Finset.sum_mul,Finset.sum_smul]
theorem gammaSecond_factor (P : Hessian) (J : Jacobian) (M : Three rank) (n k i j : Fin 4) :
    gammaSecondThree P (pullThree J M) n k i j=
      ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,
        (J k a*(∑ l : Fin 4,P l n i*J l b)*J j c) • M a b c := by
  simp only [gammaSecondThree,pullThree,Finset.smul_sum,smul_smul]
  rw [rotate_four]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [←Finset.sum_smul]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem gammaThird_factor (P : Hessian) (J : Jacobian) (M : Three rank) (n k i j : Fin 4) :
    gammaThirdThree P (pullThree J M) n k i j=
      ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,
        (J k a*J i b*(∑ l : Fin 4,P l n j*J l c)) • M a b c := by
  simp only [gammaThirdThree,pullThree,Finset.smul_sum,smul_smul]
  rw [rotate_four]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [←Finset.sum_smul]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem pullFour_gammaSecond (J : Jacobian) (Q : Hessian) (M : Three rank) (n k i j : Fin 4) :
    pullFour J (gammaSecondThree Q M) n k i j=
      ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,∑ e : Fin 4,
        (J k a*J i d*J n e*Q b e d*J j c) • M a b c := by
  let E : FiveIndex ≃ FiveIndex := {
    toFun := fun ⟨e,a,d,c,b⟩ => (a,b,c,d,e)
    invFun := fun ⟨a,b,c,d,e⟩ => (e,a,d,c,b)
    left_inv := by rintro ⟨e,a,d,c,b⟩;rfl
    right_inv := by rintro ⟨a,b,c,d,e⟩;rfl }
  have he := Fintype.sum_equiv E
    (fun z : FiveIndex => (J n z.1*J k z.2.1*J i z.2.2.1*J j z.2.2.2.1*Q z.2.2.2.2 z.1 z.2.2.1) •
      M z.2.1 z.2.2.2.2 z.2.2.2.1)
    (fun z : FiveIndex => (J k z.1*J i z.2.2.2.1*J n z.2.2.2.2*Q z.2.1 z.2.2.2.2 z.2.2.2.1*J j z.2.2.1) •
      M z.1 z.2.1 z.2.2.1) (by
        rintro ⟨e,a,d,c,b⟩
        change (J n e*J k a*J i d*J j c*Q b e d) • M a b c=
          (J k a*J i d*J n e*Q b e d*J j c) • M a b c
        congr 1
        ring)
  simpa only [pullFour,gammaSecondThree,Finset.smul_sum,smul_smul,Fintype.sum_prod_type] using he

theorem pullFour_gammaThird (J : Jacobian) (Q : Hessian) (M : Three rank) (n k i j : Fin 4) :
    pullFour J (gammaThirdThree Q M) n k i j=
      ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,∑ e : Fin 4,
        (J k a*J i b*J j d*J n e*Q c e d) • M a b c := by
  let E : FiveIndex ≃ FiveIndex := {
    toFun := fun ⟨e,a,b,d,c⟩ => (a,b,c,d,e)
    invFun := fun ⟨a,b,c,d,e⟩ => (e,a,b,d,c)
    left_inv := by rintro ⟨e,a,b,d,c⟩;rfl
    right_inv := by rintro ⟨a,b,c,d,e⟩;rfl }
  have he := Fintype.sum_equiv E
    (fun z : FiveIndex => (J n z.1*J k z.2.1*J i z.2.2.1*J j z.2.2.2.1*Q z.2.2.2.2 z.1 z.2.2.2.1) •
      M z.2.1 z.2.2.1 z.2.2.2.2)
    (fun z : FiveIndex => (J k z.1*J i z.2.1*J j z.2.2.2.1*J n z.2.2.2.2*Q z.2.2.1 z.2.2.2.2 z.2.2.2.1) •
      M z.1 z.2.1 z.2.2.1) (by
        rintro ⟨e,a,b,d,c⟩
        change (J n e*J k a*J i b*J j d*Q c e d) • M a b c=
          (J k a*J i b*J j d*J n e*Q c e d) • M a b c
        congr 1
        ring)
  simpa only [pullFour,gammaThirdThree,Finset.smul_sum,smul_smul,Fintype.sum_prod_type] using he

include hΓ in
theorem gammaSecond_transport (M : Three rank) (n k i j : Fin 4) :
    gammaSecondThree P (pullThree J M) n k i j=
      lowerSecondThree H J M n k i j+pullFour J (gammaSecondThree Q M) n k i j := by
  rw [gammaSecond_factor,pullFour_gammaSecond]
  simp_rw [hΓ]
  simp only [add_mul,mul_add,add_smul,Finset.sum_add_distrib,lowerSecondThree,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  ring

include hΓ in
theorem gammaThird_transport (M : Three rank) (n k i j : Fin 4) :
    gammaThirdThree P (pullThree J M) n k i j=
      lowerThirdThree H J M n k i j+pullFour J (gammaThirdThree Q M) n k i j := by
  rw [gammaThird_factor,pullFour_gammaThird]
  simp_rw [hΓ]
  simp only [mul_add,add_smul,Finset.sum_add_distrib,lowerThirdThree,
    Finset.mul_sum,Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  ring

include hΓ in
theorem gammaThree_transport (M : Three rank) (n k i j : Fin 4) :
    gammaThree P (pullThree J M) n k i j=
      lowerThree H J M n k i j+pullFour J (gammaThree Q M) n k i j := by
  rw [gammaThree,gammaFirst_transport J H P Q hΓ,gammaSecond_transport J H P Q hΓ,
    gammaThird_transport J H P Q hΓ]
  simp only [lowerThree,pullFour,gammaThree,smul_add,Finset.sum_add_distrib]
  abel

include hΓ in
theorem corrected_transport (M : Three rank) (C : Four rank) (n k i j : Fin 4) :
    (lowerThree H J M n k i j+pullFour J C n k i j)-gammaThree P (pullThree J M) n k i j=
      pullFour J (fun a b c d => C a b c d-gammaThree Q M a b c d) n k i j := by
  rw [gammaThree_transport J H P Q hΓ]
  simp only [pullFour,smul_sub,Finset.sum_sub_distrib]
  abel

theorem derivative_expression (M : Three rank) (C : Four rank) (n k i j : Fin 4) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,
      (((H k n a*J i b+J k a*H i n b)*J j c+J k a*J i b*H j n c) • M a b c+
       ∑ d : Fin 4,(J k a*J i b*J j c*J n d) • C d a b c))=
      lowerThree H J M n k i j+pullFour J C n k i j := by
  simp only [add_mul,add_smul,Finset.sum_add_distrib,lowerThree,lowerFirstThree,lowerSecondThree,lowerThirdThree]
  congr 1
  rw [←rotate_four (fun d a b c => (J k a*J i b*J j c*J n d) • C d a b c)]
  unfold pullFour
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  ring

theorem pullFour_conjugate (J : Jacobian) (Q₀ : MatrixFiber rank) (C : Four rank) (n k i j : Fin 4) :
    pullFour J (fun n k i j => CoulombNodeRotation.conjugationL Q₀ (C n k i j)) n k i j=
      CoulombNodeRotation.conjugationL Q₀ (pullFour J C n k i j) := by
  simp only [pullFour,map_sum,map_smul]

theorem gammaThree_conjugate (Γ : Hessian) (Q₀ : MatrixFiber rank) (F : Three rank) (n k i j : Fin 4) :
    gammaThree Γ (fun k i j => CoulombNodeRotation.conjugationL Q₀ (F k i j)) n k i j=
      CoulombNodeRotation.conjugationL Q₀ (gammaThree Γ F n k i j) := by
  simp only [gammaThree,gammaFirstThree,gammaSecondThree,gammaThirdThree,map_sum,map_add,map_smul]

section WeakChart
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  {b : Domain} {r : ℝ} (hW : w.toWindow.image⊆ball b r)
abbrev TripleIndex := Fin 4×Fin 4×Fin 4
abbrev Values (rank : ℕ) (b : Domain) (r : ℝ) := Fin 4 → Fin 4 → Fin 4 →
  Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))
abbrev Derivatives (rank : ℕ) (b : Domain) (r : ℝ) := Fin 4 → Fin 4 → Fin 4 →
  Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))

include hSmooth in
theorem tripleCoefficient_smooth (k i j a c d : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (tripleCoefficient w k i j a c d) w.chart.source :=
  ((SmoothChartTwoFormCoefficients.jacobian_smooth w hSmooth k a).mul
    (SmoothChartTwoFormCoefficients.jacobian_smooth w hSmooth i c)).mul
      (SmoothChartTwoFormCoefficients.jacobian_smooth w hSmooth j d)

include hSmooth in
theorem tripleCoefficient_derivative {x : Domain} (hx : x∈w.chart.source) (k i j a c d n : Fin 4) :
    testDerivative (tripleCoefficient w k i j a c d) x n=
      (hessian w x k n a*jacobian w x i c+jacobian w x k a*hessian w x i n c)*jacobian w x j d+
        jacobian w x k a*jacobian w x i c*hessian w x j n d := by
  have h1 := ((SmoothChartTwoFormCoefficients.coefficient_smooth w hSmooth k i a c).contDiffAt
    (w.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have h2 := ((SmoothChartTwoFormCoefficients.jacobian_smooth w hSmooth j d).contDiffAt
    (w.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  change (fderiv ℝ (fun y => SmoothChartTwoFormCoefficients.coefficient w k i a c y*jacobian w y j d) x)
    (EuclideanSpace.single n 1)=_
  rw [fderiv_fun_mul h1 h2]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [show fderiv ℝ (SmoothChartTwoFormCoefficients.coefficient w k i a c) x
      (EuclideanSpace.single n 1)=testDerivative (SmoothChartTwoFormCoefficients.coefficient w k i a c) x n from rfl,
    SmoothChartTwoFormCoefficients.coefficient_derivative w hSmooth hx k i a c n]
  change (jacobian w x k a*jacobian w x i c)*hessian w x j n d+
    jacobian w x j d*(hessian w x k n a*jacobian w x i c+jacobian w x k a*hessian w x i n c)=_
  ring

def tripleTerm (F : Values rank b r) (D : Derivatives rank b r) (k i j : Fin 4) (z : TripleIndex) :
    Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  CompactScalarGradient.gradient w.toWindow (tripleCoefficient w k i j z.1 z.2.1 z.2.2)
    (tripleCoefficient_smooth w hSmooth k i j z.1 z.2.1 z.2.2)
    (NonlinearChartSobolev.valueL w.toWindow hW (F z.1 z.2.1 z.2.2))
    (NonlinearChartSobolev.gradientL w.toWindow hW (D z.1 z.2.1 z.2.2))

def tripleDerivatives (F : Values rank b r) (D : Derivatives rank b r) (k i j : Fin 4) :
    Lp (CoefficientFiber rank) 2 w.sourceMeasure := ∑ z : TripleIndex,tripleTerm w hSmooth hW F D k i j z

theorem tripleTerm_ae (F : Values rank b r) (D : Derivatives rank b r) (k i j : Fin 4) (z : TripleIndex) :
    tripleTerm w hSmooth hW F D k i j z =ᵐ[w.sourceMeasure] fun y => WithLp.toLp 2 (fun n : Fin 4 =>
      testDerivative (tripleCoefficient w k i j z.1 z.2.1 z.2.2) y n •
        F z.1 z.2.1 z.2.2 (NonlinearChartMeasure.point w.chart y)+
      tripleCoefficient w k i j z.1 z.2.1 z.2.2 y • NonlinearChartDifferential.action (fderiv ℝ w.chart y)
        (D z.1 z.2.1 z.2.2 (NonlinearChartMeasure.point w.chart y)) n) := by
  filter_upwards [CompactScalarGradient.gradient_ae w.toWindow (tripleCoefficient w k i j z.1 z.2.1 z.2.2)
      (tripleCoefficient_smooth w hSmooth k i j z.1 z.2.1 z.2.2)
      (NonlinearChartSobolev.valueL w.toWindow hW (F z.1 z.2.1 z.2.2))
      (NonlinearChartSobolev.gradientL w.toWindow hW (D z.1 z.2.1 z.2.2)),
    NonlinearChartSobolev.valueL_ae w.toWindow hW (F z.1 z.2.1 z.2.2),
    NonlinearChartSobolev.gradientL_ae w.toWindow hW (D z.1 z.2.1 z.2.2)] with y hg hq hD
  change tripleTerm w hSmooth hW F D k i j z y=_ at hg
  rw [hg]
  apply PiLp.ext
  intro n
  simp only [WeakCutoff.cutoffGradient_apply,PiLp.toLp_apply,hq,hD]

theorem tripleDerivatives_ae (F : Values rank b r) (D : Derivatives rank b r) (k i j : Fin 4) :
    tripleDerivatives w hSmooth hW F D k i j =ᵐ[w.sourceMeasure] fun y => WithLp.toLp 2 (fun n : Fin 4 =>
      ∑ z : TripleIndex,(testDerivative (tripleCoefficient w k i j z.1 z.2.1 z.2.2) y n •
        F z.1 z.2.1 z.2.2 (NonlinearChartMeasure.point w.chart y)+
      tripleCoefficient w k i j z.1 z.2.1 z.2.2 y • NonlinearChartDifferential.action (fderiv ℝ w.chart y)
        (D z.1 z.2.1 z.2.2 (NonlinearChartMeasure.point w.chart y)) n)) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae w.sourceMeasure 2 Finset.univ
      (fun z : TripleIndex => tripleTerm w hSmooth hW F D k i j z),
    ae_all_iff.mpr (fun z : TripleIndex => tripleTerm_ae w hSmooth hW F D k i j z)] with y hs hd
  change tripleDerivatives w hSmooth hW F D k i j y=_ at hs
  rw [hs]
  apply PiLp.ext
  intro n
  have he := map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) n)
    (fun z : TripleIndex => tripleTerm w hSmooth hW F D k i j z y) Finset.univ
  change (∑ z : TripleIndex,tripleTerm w hSmooth hW F D k i j z y) n=
    ∑ z : TripleIndex,tripleTerm w hSmooth hW F D k i j z y n at he
  rw [he]
  exact Finset.sum_congr rfl (fun z _ => congrArg (fun v : CoefficientFiber rank => v n) (hd z))

theorem tripleDerivatives_explicit (F : Values rank b r) (D : Derivatives rank b r) (k i j : Fin 4) :
    tripleDerivatives w hSmooth hW F D k i j =ᵐ[w.sourceMeasure] fun y => WithLp.toLp 2 (fun n : Fin 4 =>
      lowerThree (hessian w y) (jacobian w y)
        (fun a b c => F a b c (NonlinearChartMeasure.point w.chart y)) n k i j+
      pullFour (jacobian w y) (fun n a b c => D a b c (NonlinearChartMeasure.point w.chart y) n) n k i j) := by
  filter_upwards [tripleDerivatives_ae w hSmooth hW F D k i j,
    ae_restrict_mem w.open_patch.measurableSet] with y hd hy
  rw [hd]
  apply PiLp.ext
  intro n
  simp only [PiLp.toLp_apply]
  simp_rw [tripleCoefficient_derivative w hSmooth (w.patch_source hy)]
  simp only [Fintype.sum_prod_type,tripleCoefficient,NonlinearChartDifferential.action_apply,
    Finset.smul_sum,smul_smul]
  exact derivative_expression (jacobian w y) (hessian w y) _ _ n k i j

/-- The literal four-Jacobian pull, as a genuine L2 coefficient class.
The zero zeroth-order input removes only the differentiated scalar term. -/
def pullFourClass (D : Derivatives rank b r) (k i j : Fin 4) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  tripleDerivatives w hSmooth hW (fun _ _ _ => 0) D k i j

theorem pullFourClass_ae (D : Derivatives rank b r) (k i j : Fin 4) :
    pullFourClass w hSmooth hW D k i j =ᵐ[w.sourceMeasure] fun y => WithLp.toLp 2 (fun n : Fin 4 =>
      pullFour (jacobian w y) (fun n a b c => D a b c (NonlinearChartMeasure.point w.chart y) n) n k i j) := by
  have hz := (NonlinearChartRestriction.quasiFrom w.toWindow
    (NonlinearChartSobolev.image_measure_le w.toWindow hW)).ae
    (Lp.coeFn_zero (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  filter_upwards [tripleDerivatives_explicit w hSmooth hW (fun _ _ _ => 0) D k i j,hz] with y hd hz
  change (0 : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))) (NonlinearChartMeasure.point w.chart y)=
    (0 : MatrixFiber rank) at hz
  rw [hz] at hd
  change tripleDerivatives w hSmooth hW (fun _ _ _ => 0) D k i j y=_
  rw [hd]
  apply PiLp.ext
  intro n
  simp [lowerThree,lowerFirstThree,lowerSecondThree,lowerThirdThree]

theorem triple_weakGradient (hr : 0<r) (F : Values rank b r) (D : Derivatives rank b r)
    (hD : ∀ a c d,WeakGradient (ball b r) (F a c d) (D a c d)) (k i j : Fin 4) :
    WeakGradient w.U (pullThreeClass w hW 2 (by norm_num) F k i j)
      (tripleDerivatives w hSmooth hW F D k i j) :=
  SmoothChartTwoFormH1.weakGradient_sum Finset.univ _ _ (fun z _ =>
    CompactScalarGradient.weakGradient w.toWindow (tripleCoefficient w k i j z.1 z.2.1 z.2.2)
      (tripleCoefficient_smooth w hSmooth k i j z.1 z.2.1 z.2.2)
      (NonlinearChartSobolev.valueL w.toWindow hW (F z.1 z.2.1 z.2.2))
      (NonlinearChartSobolev.gradientL w.toWindow hW (D z.1 z.2.1 z.2.2))
      (NonlinearChartSobolev.weakGradient_pull w.toWindow hW hr _ _ (hD z.1 z.2.1 z.2.2)))

theorem triple_covariant (hr : 0<r) (a : Domain → CoefficientFiber rank)
    (F : Values rank b r) (D C : Derivatives rank b r)
    (hD : ∀ k i j,WeakGradient (ball b r) (F k i j) (D k i j))
    (hC : ∀ k i j,C k i j =ᵐ[domainMeasure (ball b r)] fun x => D k i j x+
      WeakNeumannSolver.coefficientBracket (a x) (F k i j x)) (k i j : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient w.U
      (GeometricRelativeDerivativeNativeTransport.pulledConnection w a)
      (pullThreeClass w hW 2 (by norm_num) F k i j) (tripleDerivatives w hSmooth hW F C k i j) :=
  CompactScalarGradient.sum_covariant w.toWindow Finset.univ
    (GeometricRelativeDerivativeNativeTransport.pulledConnection w a) _ _ (fun z _ =>
    CompactScalarGradient.covariant_gradient w.toWindow (tripleCoefficient w k i j z.1 z.2.1 z.2.2)
      (tripleCoefficient_smooth w hSmooth k i j z.1 z.2.1 z.2.2)
      (GeometricRelativeDerivativeNativeTransport.pulledConnection w a)
      (NonlinearChartSobolev.valueL w.toWindow hW (F z.1 z.2.1 z.2.2))
      (NonlinearChartSobolev.gradientL w.toWindow hW (D z.1 z.2.1 z.2.2))
      (NonlinearChartSobolev.gradientL w.toWindow hW (C z.1 z.2.1 z.2.2))
      (NonlinearChartSobolev.weakGradient_pull w.toWindow hW hr _ _ (hD z.1 z.2.1 z.2.2))
      (GeometricRelativeDerivativeNativeTransport.pull_relation w hW a _ _ _ (hC z.1 z.2.1 z.2.2)))

end WeakChart

section Manifold
open Bundle Manifold ManifoldTangentMetric ManifoldSobolevChart
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p q : M) (w : Window2)
  (hS : w.chart.source⊆(transition p q).source) (hA : EqOn w.chart (transition p q) w.chart.source)

include hS hA in
theorem actual_corrected_transport {y : Domain} (hy : y∈w.chart.source)
    (F : Three rank) (C : Four rank) (n k i j : Fin 4) :
    (lowerThree (hessian w y) (jacobian w y) F n k i j+pullFour (jacobian w y) C n k i j)-
      gammaThree (MetricChristoffelCurvature.christoffel (metric p) y) (pullThree (jacobian w y) F) n k i j=
    pullFour (jacobian w y) (fun a b c d => C a b c d-
      gammaThree (MetricChristoffelCurvature.christoffel (metric q) (w.chart y)) F a b c d) n k i j := by
  apply corrected_transport (jacobian w y) (hessian w y)
    (MetricChristoffelCurvature.christoffel (metric p) y) (MetricChristoffelCurvature.christoffel (metric q) (w.chart y))
  intro a i b
  have hc := ManifoldChristoffelTransport.christoffel_law p q w hS hA hy i a b
  rw [C2ChartCalculus.hessian_symm w hy i a,Finset.sum_comm] at hc
  simpa only [mul_comm] using hc

variable {q} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (s : IntrinsicMetricPatch.Patch q) (hBU : ball b r⊆s.U)
  (P₀ : DiscreteRelativeGenerator.Node G b r) (R₀ : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ a,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x a))
  (hSource : R₀.gauged P₀.physical=SmoothConnectionGauge.valueLp b r B hB)

def nativeFirst : Values rank b r := fun k i j => NodeIntrinsicCurvatureDerivative.firstMetric s hBU P₀ R₀ B hB i j k
def nativeOrdinary (hr : 0<r) : Derivatives rank b r := fun k i j =>
  NodeIntrinsicCurvatureDerivative.firstGradient s hBU P₀ R₀ B hB hSource hr i j k
def nativeCovariant : Derivatives rank b r := fun k i j =>
  NodeIntrinsicCurvatureDerivative.firstGaugeCovariant s hBU P₀ R₀ B hB i j k

theorem nativeOrdinary_weak (hr : 0<r) (k i j : Fin 4) :
    WeakGradient (ball b r) (nativeFirst s hBU P₀ R₀ B hB k i j)
      (nativeOrdinary s hBU P₀ R₀ B hB hSource hr k i j) :=
  NodeIntrinsicCurvatureDerivative.firstGradient_weak s hBU P₀ R₀ B hB hSource hr i j k

theorem nativeCovariant_relation (hr : 0<r) (k i j : Fin 4) :
    nativeCovariant s hBU P₀ R₀ B hB k i j =ᵐ[domainMeasure (ball b r)] fun x =>
      nativeOrdinary s hBU P₀ R₀ B hB hSource hr k i j x+
        WeakNeumannSolver.coefficientBracket (P₀.connection.four x) (nativeFirst s hBU P₀ R₀ B hB k i j x) := by
  filter_upwards [Lp.coeFn_sub (NodeIntrinsicCurvatureDerivative.firstGaugeCovariant s hBU P₀ R₀ B hB i j k)
      (WeakNeumannSolver.bracketL (domainMeasure (ball b r)) P₀.connection.four
        (NodeIntrinsicCurvatureDerivative.firstMetricFour s hBU P₀ R₀ B hB hSource hr i j k)),
    WeakNeumannSolver.bracketL_ae (domainMeasure (ball b r)) P₀.connection.four
      (NodeIntrinsicCurvatureDerivative.firstMetricFour s hBU P₀ R₀ B hB hSource hr i j k),
    NodeIntrinsicCurvatureDerivative.firstMetricFour_ae s hBU P₀ R₀ B hB hSource hr i j k] with x hD hbr hM
  change NodeIntrinsicCurvatureDerivative.firstGradient s hBU P₀ R₀ B hB hSource hr i j k x=_ at hD
  simp only [Pi.sub_apply] at hD
  rw [hbr,hM] at hD
  exact (sub_add_cancel _ _).symm.trans (congrArg (fun v : CoefficientFiber rank =>
    v+WeakNeumannSolver.coefficientBracket (P₀.connection.four x) (nativeFirst s hBU P₀ R₀ B hB k i j x)) hD.symm)

theorem nativeSecond_relation (n k i j : Fin 4) : ∀ᵐ x ∂domainMeasure (ball b r),
    NodeIntrinsicCurvatureDerivative.secondMetric s hBU P₀ R₀ B hB i j k x n=
      nativeCovariant s hBU P₀ R₀ B hB k i j x n-
        gammaThree (MetricChristoffelCurvature.christoffel (metric q) x)
          (fun k i j => nativeFirst s hBU P₀ R₀ B hB k i j x) n k i j := by
  filter_upwards [Lp.coeFn_sub (NodeIntrinsicCurvatureDerivative.firstGaugeCovariant s hBU P₀ R₀ B hB i j k)
      (NodeIntrinsicCurvatureDerivative.secondCorrection s hBU P₀ R₀ B hB i j k),
    NodeIntrinsicCurvatureDerivative.secondCorrection_ae s hBU P₀ R₀ B hB i j k] with x hN hΓ
  change NodeIntrinsicCurvatureDerivative.secondMetric s hBU P₀ R₀ B hB i j k x=_ at hN
  rw [hN]
  simp only [Pi.sub_apply,PiLp.sub_apply]
  rw [hΓ]
  rfl

variable (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hW : w.toWindow.image⊆ball b r)

def chartFirst (k i j : Fin 4) : Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  pullThreeClass w hW 2 (by norm_num) (nativeFirst s hBU P₀ R₀ B hB) k i j
def chartOrdinary (hr : 0<r) (k i j : Fin 4) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  tripleDerivatives w hSmooth hW (nativeFirst s hBU P₀ R₀ B hB) (nativeOrdinary s hBU P₀ R₀ B hB hSource hr) k i j
def chartCovariant (k i j : Fin 4) : Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  tripleDerivatives w hSmooth hW (nativeFirst s hBU P₀ R₀ B hB) (nativeCovariant s hBU P₀ R₀ B hB) k i j
def chartSecond (y : Domain) (n k i j : Fin 4) : MatrixFiber rank :=
  chartCovariant w s hBU P₀ R₀ B hB hSmooth hW k i j y n-
    gammaThree (MetricChristoffelCurvature.christoffel (metric p) y)
      (fun k i j => chartFirst w s hBU P₀ R₀ B hB hW k i j y) n k i j

theorem chart_weakGradient (hr : 0<r) (k i j : Fin 4) :
    WeakGradient w.U (chartFirst w s hBU P₀ R₀ B hB hW k i j)
      (chartOrdinary w s hBU P₀ R₀ B hB hSource hSmooth hW hr k i j) :=
  triple_weakGradient w hSmooth hW hr _ _ (nativeOrdinary_weak s hBU P₀ R₀ B hB hSource hr) k i j

include hSource in
theorem chart_covariantGradient (hr : 0<r) (k i j : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient w.U
      (GeometricRelativeDerivativeNativeTransport.pulledConnection w P₀.connection.four)
      (chartFirst w s hBU P₀ R₀ B hB hW k i j) (chartCovariant w s hBU P₀ R₀ B hB hSmooth hW k i j) :=
  triple_covariant w hSmooth hW hr P₀.connection.four _ _ _
    (nativeOrdinary_weak s hBU P₀ R₀ B hB hSource hr)
    (nativeCovariant_relation s hBU P₀ R₀ B hB hSource hr) k i j

include hS hA in
theorem chartSecond_transport_ae (n k i j : Fin 4) : ∀ᵐ y ∂w.sourceMeasure,
    chartSecond p w s hBU P₀ R₀ B hB hSmooth hW y n k i j=
      pullFour (jacobian w y) (fun n k i j => NodeIntrinsicCurvatureDerivative.secondMetric s hBU P₀ R₀ B hB
        i j k (NonlinearChartMeasure.point w.chart y) n) n k i j := by
  have hN := (NonlinearChartRestriction.quasiFrom w.toWindow
    (NonlinearChartSobolev.image_measure_le w.toWindow hW)).ae
    (ae_all_iff.mpr (fun n : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 =>
      ae_all_iff.mpr (fun j : Fin 4 => nativeSecond_relation s hBU P₀ R₀ B hB n k i j)))))
  filter_upwards [tripleDerivatives_explicit w hSmooth hW (nativeFirst s hBU P₀ R₀ B hB)
      (nativeCovariant s hBU P₀ R₀ B hB) k i j,
    ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
      pullThreeClass_ae w hW 2 (by norm_num) (nativeFirst s hBU P₀ R₀ B hB) k i j))),
    hN,ae_restrict_mem w.open_patch.measurableSet] with y hD hM hN hy
  have hval : (fun k i j => chartFirst w s hBU P₀ R₀ B hB hW k i j y)=
      pullThree (jacobian w y) (fun k i j => nativeFirst s hBU P₀ R₀ B hB k i j
        (NonlinearChartMeasure.point w.chart y)) := funext (fun k => funext (fun i => funext (fun j => hM k i j)))
  change tripleDerivatives w hSmooth hW (nativeFirst s hBU P₀ R₀ B hB)
      (nativeCovariant s hBU P₀ R₀ B hB) k i j y n-_= _
  rw [hD,hval,PiLp.toLp_apply]
  have hc := actual_corrected_transport p q w hS hA (w.patch_source hy)
    (fun k i j => nativeFirst s hBU P₀ R₀ B hB k i j (NonlinearChartMeasure.point w.chart y))
    (fun n k i j => nativeCovariant s hBU P₀ R₀ B hB k i j (NonlinearChartMeasure.point w.chart y) n) n k i j
  rw [←NonlinearChartMeasure.point_eq w.chart (w.patch_source hy)] at hc
  apply hc.trans
  unfold pullFour
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg (fun v : MatrixFiber rank => (jacobian w y n a*jacobian w y k b*jacobian w y i c*jacobian w y j d) • v)
    (hN a b c d).symm

include hS hA in
theorem chartSecond_class_ae (k i j : Fin 4) :
    pullFourClass w hSmooth hW (fun k i j => NodeIntrinsicCurvatureDerivative.secondMetric s hBU P₀ R₀ B hB i j k) k i j
      =ᵐ[w.sourceMeasure] fun y => WithLp.toLp 2 (fun n : Fin 4 =>
        chartSecond p w s hBU P₀ R₀ B hB hSmooth hW y n k i j) := by
  filter_upwards [pullFourClass_ae w hSmooth hW
      (fun k i j => NodeIntrinsicCurvatureDerivative.secondMetric s hBU P₀ R₀ B hB i j k) k i j,
    ae_all_iff.mpr (fun n : Fin 4 => chartSecond_transport_ae p w hS hA s hBU P₀ R₀ B hB hSmooth hW n k i j)] with y hp hn
  rw [hp]
  apply PiLp.ext
  intro n
  exact (hn n).symm

include hS hA in
theorem chartSecond_memLp (k i j : Fin 4) : MemLp (fun y => WithLp.toLp 2 (fun n : Fin 4 =>
    chartSecond p w s hBU P₀ R₀ B hB hSmooth hW y n k i j)) 2 w.sourceMeasure :=
  (Lp.memLp (pullFourClass w hSmooth hW
    (fun k i j => NodeIntrinsicCurvatureDerivative.secondMetric s hBU P₀ R₀ B hB i j k) k i j)).ae_eq
    (chartSecond_class_ae p w hS hA s hBU P₀ R₀ B hB hSmooth hW k i j)

include hS hA hSource in
theorem chartSecond_source_ae (hr : 0<r) (n k i j : Fin 4) : ∀ᵐ y ∂w.sourceMeasure,
    chartSecond p w s hBU P₀ R₀ B hB hSmooth hW y n k i j=
      CoulombNodeRotation.conjugationL
        (NodeHigherCovariantCurvatureRegularity.effective P₀ R₀ (NonlinearChartMeasure.point w.chart y))
        (pullFour (jacobian w y) (fun n k i j => NodeIntrinsicCurvatureDerivative.secondSource (p := q) B
          (NonlinearChartMeasure.point w.chart y) i j k n) n k i j) := by
  have hn := (NonlinearChartRestriction.quasiFrom w.toWindow
    (NonlinearChartSobolev.image_measure_le w.toWindow hW)).ae
    (ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
      NodeIntrinsicCurvatureDerivative.secondMetric_source_ae s hBU P₀ R₀ B hB hSource hr i j k))))
  filter_upwards [chartSecond_transport_ae p w hS hA s hBU P₀ R₀ B hB hSmooth hW n k i j,hn] with y hc hn
  rw [hc,←pullFour_conjugate]
  unfold pullFour
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg (fun v : MatrixFiber rank => (jacobian w y n a*jacobian w y k b*jacobian w y i c*jacobian w y j d) • v)
    (congrArg (fun C : CoefficientFiber rank => C a) (hn c d b))

end Manifold

section GraphCovariant
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable (b : Domain) {r : ℝ} (hr : 0<r)
  (A₀ : Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)))
  (F : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (D C : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
  (hw : WeakGradient (ball b r) F D)
  (hc : WeakCovariantGauge.HasCovariantGradient (ball b r) A₀ F C)

include hc in
theorem graph_covariant_eq : CriticalWeakCovariantTransfer.covariant b hr A₀
    (GeometricCovariantCurvatureOverlap.ofWeakGradient F D hw)=C := by
  have hnew : WeakCovariantGauge.HasCovariantGradient (ball b r) A₀ F
      (CriticalWeakCovariantTransfer.covariant b hr A₀ (GeometricCovariantCurvatureOverlap.ofWeakGradient F D hw)) := by
    apply SmoothWeakGradient.weakGradient_congr hw (EventuallyEq.refl _ _)
    filter_upwards [CriticalWeakCovariantTransfer.covariant_ae b hr A₀
      (GeometricCovariantCurvatureOverlap.ofWeakGradient F D hw)] with x he
    apply PiLp.ext
    intro n
    change D x n=CriticalWeakCovariantTransfer.covariant b hr A₀
      (GeometricCovariantCurvatureOverlap.ofWeakGradient F D hw) x n-⁅A₀ x n,F x⁆
    rw [he n]
    exact (add_sub_cancel_right _ _).symm
  exact GeometricRelativeDerivativeNativeTransport.covariant_unique isOpen_ball A₀ F _ _ hnew hc

theorem covariant_conjugate_ae (S : BoundedCriticalH1Multiplier.Field rank b r)
    (hS : ∀ᵐ x ∂domainMeasure (ball b r),S.value x*MatrixFiber.transpose (S.value x)=1)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)))
    (hAffine : ∀ᵐ x ∂domainMeasure (ball b r),∀ n : Fin 4,S.gradient x n=S.value x*a x n-A x n*S.value x)
    (L R : SobolevTraceLinear.Space rank b r)
    (hGraph : CriticalWeakCovariantTransfer.conjugate b hr S L=R) : ∀ᵐ x ∂domainMeasure (ball b r),∀ n : Fin 4,
    CriticalWeakCovariantTransfer.covariant b hr a R x n=
      CoulombNodeRotation.conjugationL (S.value x) (CriticalWeakCovariantTransfer.covariant b hr A L x n) := by
  have he := CriticalWeakCovariantTransfer.covariant_eq b hr S hS A a hAffine L
  rw [hGraph] at he
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae (BoundedCriticalFieldAlgebra.valueTwo b S)
      (CriticalWeakCovariantTransfer.orthogonalTwo b S hS) (CriticalWeakCovariantTransfer.covariant b hr A L),
    BoundedCriticalFieldAlgebra.valueTwo_ae b S] with x ha hval
  have hh := congrArg (fun C : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) => C x) he
  intro n
  simpa only [hval,GaugeForcing.action_apply,CoulombNodeRotation.conjugationL_apply] using
    congrArg (fun C : CoefficientFiber rank => C n) (hh.trans ha)

end GraphCovariant

structure NodeSource {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank} (P : DiscreteRelativeGenerator.Node G b r) where
  gauge : SobolevGroupGauge.Data G b r
  image : MatrixConnection rank
  smooth : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (fun x => image x j)
  lie : ∀ x j,image x j∈G.lie
  equation : gauge.gauged P.physical=SmoothConnectionGauge.valueLp b r image smooth

section OutputSource
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))

include hpositive in
theorem nonempty_nodeSource (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : Nonempty (NodeSource (O.node t)) := by
  obtain ⟨R,B,hB,hLie,hSource⟩ := ConstructedPositiveCurvatureRegularity.node_has_representative O hpositive
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  refine ⟨⟨R,B,hB,hLie,?_⟩⟩
  simpa only [projIcc_of_mem hT.le t.property] using hSource

def nodeSource (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : NodeSource (O.node t) :=
  Classical.choice (nonempty_nodeSource O hpositive t ht)

end OutputSource

section PrincipalOverlap
open Bundle Manifold ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  (y : Domain) {bL bR : Domain} {rL rR : ℝ} (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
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
  (hpositiveL : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
    (GeometricPhysicalBallPath.connectionPath G c i hBL u t))
  (hpositiveR : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
    (GeometricPhysicalBallPath.connectionPath G c j hBR u t))
  (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
local notation "LS" => nodeSource U hpositiveL t ht
local notation "RS" => nodeSource V hpositiveR t ht
local notation "sL" => GeometricCovariantCurvatureOverlap.leftSmooth G c o y d
local notation "sR" => GeometricCovariantCurvatureOverlap.rightSmooth G c o y d
local notation "ML" => chartFirst wL (CompactBundleCover.patches i) hBL (U.node t)
  (NodeSource.gauge (nodeSource U hpositiveL t ht)) (NodeSource.image (nodeSource U hpositiveL t ht))
  (NodeSource.smooth (nodeSource U hpositiveL t ht)) hL
local notation "MR" => chartFirst wR (CompactBundleCover.patches j) hBR (V.node t)
  (NodeSource.gauge (nodeSource V hpositiveR t ht)) (NodeSource.image (nodeSource V hpositiveR t ht))
  (NodeSource.smooth (nodeSource V hpositiveR t ht)) hR
local notation "DL" => chartOrdinary wL (CompactBundleCover.patches i) hBL (U.node t)
  (NodeSource.gauge (nodeSource U hpositiveL t ht)) (NodeSource.image (nodeSource U hpositiveL t ht))
  (NodeSource.smooth (nodeSource U hpositiveL t ht)) (NodeSource.equation (nodeSource U hpositiveL t ht)) sL hL hrL
local notation "DR" => chartOrdinary wR (CompactBundleCover.patches j) hBR (V.node t)
  (NodeSource.gauge (nodeSource V hpositiveR t ht)) (NodeSource.image (nodeSource V hpositiveR t ht))
  (NodeSource.smooth (nodeSource V hpositiveR t ht)) (NodeSource.equation (nodeSource V hpositiveR t ht)) sR hR hrR

def leftGraph (k a b : Fin 4) : SobolevTraceLinear.Space rank y d.radius :=
  GeometricCovariantCurvatureOverlap.ofWeakGradient (ML k a b) (DL k a b)
    (chart_weakGradient wL (CompactBundleCover.patches i) hBL (U.node t) (LS).gauge (LS).image (LS).smooth
      (LS).equation sL hL hrL k a b)
def rightGraph (k a b : Fin 4) : SobolevTraceLinear.Space rank y d.radius :=
  GeometricCovariantCurvatureOverlap.ofWeakGradient (MR k a b) (DR k a b)
    (chart_weakGradient wR (CompactBundleCover.patches j) hBR (V.node t) (RS).gauge (RS).image (RS).smooth
      (RS).equation sR hR hrR k a b)
def leftCovariant (k a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  chartCovariant wL (CompactBundleCover.patches i) hBL (U.node t) (LS).gauge (LS).image (LS).smooth sL hL k a b
def rightCovariant (k a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  chartCovariant wR (CompactBundleCover.patches j) hBR (V.node t) (RS).gauge (RS).image (RS).smooth sR hR k a b
def leftSecond (x : Domain) : Four rank :=
  chartSecond (e).center wL (CompactBundleCover.patches i) hBL (U.node t) (LS).gauge (LS).image (LS).smooth sL hL x
def rightSecond (x : Domain) : Four rank :=
  chartSecond (e).center wR (CompactBundleCover.patches j) hBR (V.node t) (RS).gauge (RS).image (RS).smooth sR hR x

theorem leftSecond_memLp (k a b : Fin 4) : MemLp (fun x => WithLp.toLp 2 (fun n : Fin 4 =>
    leftSecond G c o y d hBL u U hpositiveL t ht x n k a b)) 2 μ :=
  chartSecond_memLp (e).center wL (e).left_source (e).left_agrees (CompactBundleCover.patches i) hBL
    (U.node t) (LS).gauge (LS).image (LS).smooth sL hL k a b

theorem rightSecond_memLp (k a b : Fin 4) : MemLp (fun x => WithLp.toLp 2 (fun n : Fin 4 =>
    rightSecond G c o y d hBR u V hpositiveR t ht x n k a b)) 2 μ :=
  chartSecond_memLp (e).center wR (e).right_source (e).right_agrees (CompactBundleCover.patches j) hBR
    (V.node t) (RS).gauge (RS).image (RS).smooth sR hR k a b

theorem leftGraph_value_ae (k a b : Fin 4) : SobolevTraceLinear.graphValue
    (leftGraph G c o y d hBL u U hpositiveL hrL t ht k a b) =ᵐ[μ] fun x =>
      IntrinsicThreeTensorChartTransport.leftIntrinsic G c o y d hBL u U hpositiveL hrL t x k a b := by
  have hSrc : (LS).gauge.gauged (U.node (projIcc 0 T hT.le (t : ℝ))).physical=
      SmoothConnectionGauge.valueLp bL rL (LS).image (LS).smooth := by
    simpa only [projIcc_of_mem hT.le t.property] using (LS).equation
  have he := IntrinsicThreeTensorChartTransport.actual_node_class_ae (e).center (CompactBundleCover.centers i)
    wL (e).left_source (e).left_agrees U hpositiveL hrL sL hL (CompactBundleCover.patches i) hBL
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) (LS).gauge (LS).image (LS).smooth hSrc k a b
  change Filter.EventuallyEq (MeasureTheory.ae μ) _ _ at he
  have htproj : projIcc 0 T hT.le (t : ℝ) = t := by
    simp only [projIcc_of_mem hT.le t.property]
  simp only [htproj] at he
  change ML k a b =ᵐ[μ] _ at he
  rw [leftGraph,GeometricCovariantCurvatureOverlap.ofWeakGradient_value]
  simpa only [IntrinsicThreeTensorChartTransport.leftIntrinsic] using he

theorem rightGraph_value_ae (k a b : Fin 4) : SobolevTraceLinear.graphValue
    (rightGraph G c o y d hBR u V hpositiveR hrR t ht k a b) =ᵐ[μ] fun x =>
      IntrinsicThreeTensorChartTransport.rightIntrinsic G c o y d hBR u V hpositiveR hrR t x k a b := by
  have hSrc : (RS).gauge.gauged (V.node (projIcc 0 T hT.le (t : ℝ))).physical=
      SmoothConnectionGauge.valueLp bR rR (RS).image (RS).smooth := by
    simpa only [projIcc_of_mem hT.le t.property] using (RS).equation
  have he := IntrinsicThreeTensorChartTransport.actual_node_class_ae (e).center (CompactBundleCover.centers j)
    wR (e).right_source (e).right_agrees V hpositiveR hrR sR hR (CompactBundleCover.patches j) hBR
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) (RS).gauge (RS).image (RS).smooth hSrc k a b
  change Filter.EventuallyEq (MeasureTheory.ae μ) _ _ at he
  have htproj : projIcc 0 T hT.le (t : ℝ) = t := by
    simp only [projIcc_of_mem hT.le t.property]
  simp only [htproj] at he
  change MR k a b =ᵐ[μ] _ at he
  rw [rightGraph,GeometricCovariantCurvatureOverlap.ofWeakGradient_value]
  simpa only [IntrinsicThreeTensorChartTransport.rightIntrinsic] using he

local notation "S" => GeometricSpatialOverlapGauge.criticalField G c o y d hBL hBR u U V hrL hrR t
local notation "AL" => GeometricSpatialOverlapGauge.leftConnectionFour G c o y d hBL u U t
local notation "AR" => GeometricSpatialOverlapGauge.rightConnectionFour G c o y d hBR u V t

theorem conjugate_left_eq_right (k a b : Fin 4) :
    CriticalWeakCovariantTransfer.conjugate y d.positive S (leftGraph G c o y d hBL u U hpositiveL hrL t ht k a b)=
      rightGraph G c o y d hBR u V hpositiveR hrR t ht k a b := by
  apply GeometricCovariantCurvatureOverlap.graph_eq_of_value_eq
  apply Lp.ext
  filter_upwards [CriticalWeakCovariantTransfer.value_ae y d.positive S
      (leftGraph G c o y d hBL u U hpositiveL hrL t ht k a b),
    leftGraph_value_ae G c o y d hBL u U hpositiveL hrL t ht k a b,
    rightGraph_value_ae G c o y d hBR u V hpositiveR hrR t ht k a b,
    IntrinsicThreeTensorChartTransport.actual_principal_overlap_ae G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht,
    GeometricSpatialOverlapGauge.critical_value_ae G c o y d hBL hBR u U V hrL hrR t] with x hv hl hr hc hS
  exact hv.trans ((congrArg₂ (fun Q F : MatrixFiber rank => MatrixFiber.transpose Q*F*Q) hS hl).trans
    ((hc k a b).symm.trans hr.symm))

theorem leftCovariant_graph_eq (k a b : Fin 4) :
    CriticalWeakCovariantTransfer.covariant y d.positive AL (leftGraph G c o y d hBL u U hpositiveL hrL t ht k a b)=
      leftCovariant G c o y d hBL u U hpositiveL t ht k a b := by
  have hA : AL =ᵐ[μ] GeometricRelativeDerivativeNativeTransport.pulledConnection wL (U.node t).connection.four :=
    NonlinearChartDifferential.pullL_ae (e).leftWindow (ConstructedGaugeChart.image_measure_le (e).leftWindow hL)
      4 (by norm_num) (U.node t).connection.four
  have hc := (chart_covariantGradient wL (CompactBundleCover.patches i) hBL (U.node t) (LS).gauge (LS).image
    (LS).smooth (LS).equation sL hL hrL k a b).congr hA.symm (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  exact graph_covariant_eq y d.positive AL _ _ _
    (chart_weakGradient wL (CompactBundleCover.patches i) hBL (U.node t) (LS).gauge (LS).image (LS).smooth
      (LS).equation sL hL hrL k a b) hc

theorem rightCovariant_graph_eq (k a b : Fin 4) :
    CriticalWeakCovariantTransfer.covariant y d.positive AR (rightGraph G c o y d hBR u V hpositiveR hrR t ht k a b)=
      rightCovariant G c o y d hBR u V hpositiveR t ht k a b := by
  have hA : AR =ᵐ[μ] GeometricRelativeDerivativeNativeTransport.pulledConnection wR (V.node t).connection.four :=
    NonlinearChartDifferential.pullL_ae (e).rightWindow (ConstructedGaugeChart.image_measure_le (e).rightWindow hR)
      4 (by norm_num) (V.node t).connection.four
  have hc := (chart_covariantGradient wR (CompactBundleCover.patches j) hBR (V.node t) (RS).gauge (RS).image
    (RS).smooth (RS).equation sR hR hrR k a b).congr hA.symm (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  exact graph_covariant_eq y d.positive AR _ _ _
    (chart_weakGradient wR (CompactBundleCover.patches j) hBR (V.node t) (RS).gauge (RS).image (RS).smooth
      (RS).equation sR hR hrR k a b) hc

include hrL hrR in
theorem actual_principal_overlap_ae (n k a b : Fin 4) : ∀ᵐ x ∂μ,
    rightSecond G c o y d hBR u V hpositiveR t ht x n k a b=
      CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
        (leftSecond G c o y d hBL u U hpositiveL t ht x n k a b) := by
  have hc := covariant_conjugate_ae y d.positive S
    (GeometricSpatialOverlapGauge.critical_orthogonal G c o y d hBL hBR u U V hrL hrR t) AL AR
    (GeometricSpatialOverlapGauge.critical_equation G c o y d hBL hBR u U V hrL hrR t)
    (leftGraph G c o y d hBL u U hpositiveL hrL t ht k a b)
    (rightGraph G c o y d hBR u V hpositiveR hrR t ht k a b)
    (conjugate_left_eq_right G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht k a b)
  rw [leftCovariant_graph_eq G c o y d hBL u U hpositiveL hrL t ht k a b,
    rightCovariant_graph_eq G c o y d hBR u V hpositiveR hrR t ht k a b] at hc
  have hm (k a b : Fin 4) : SobolevTraceLinear.graphValue
      (rightGraph G c o y d hBR u V hpositiveR hrR t ht k a b) =ᵐ[μ] fun x =>
      CoulombNodeRotation.conjugationL ((S).value x)
        (SobolevTraceLinear.graphValue (leftGraph G c o y d hBL u U hpositiveL hrL t ht k a b) x) := by
    have hv := CriticalWeakCovariantTransfer.value_ae y d.positive S
      (leftGraph G c o y d hBL u U hpositiveL hrL t ht k a b)
    have hg := conjugate_left_eq_right G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht k a b
    have he : SobolevTraceLinear.graphValue (rightGraph G c o y d hBR u V hpositiveR hrR t ht k a b) =ᵐ[μ]
        SobolevTraceLinear.graphValue (CriticalWeakCovariantTransfer.conjugate y d.positive S
          (leftGraph G c o y d hBL u U hpositiveL hrL t ht k a b)) :=
      Eventually.of_forall (fun x => congrArg (fun F : SobolevTraceLinear.Space rank y d.radius =>
        SobolevTraceLinear.graphValue F x) hg.symm)
    exact he.trans hv
  filter_upwards [hc,ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun b : Fin 4 => hm k a b))),
    GeometricSpatialOverlapGauge.critical_value_ae G c o y d hBL hBR u U V hrL hrR t] with x hc hm hS
  have hM : (fun k a b => MR k a b x)=fun k a b => CoulombNodeRotation.conjugationL ((S).value x) (ML k a b x) :=
    funext (fun k => funext (fun a => funext (fun b => hm k a b)))
  change rightCovariant G c o y d hBR u V hpositiveR t ht k a b x n-
    gammaThree (MetricChristoffelCurvature.christoffel (metric (e).center) x) (fun k a b => MR k a b x) n k a b=_
  change _=CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
    (leftCovariant G c o y d hBL u U hpositiveL t ht k a b x n-
      gammaThree (MetricChristoffelCurvature.christoffel (metric (e).center) x) (fun k a b => ML k a b x) n k a b)
  rw [hc n,←hS,hM,gammaThree_conjugate,map_sub]

include hrL hrR in
theorem actual_metric_contraction_overlap_ae : ∀ᵐ x ∂μ,
    IntrinsicFourTensorEnergy.fourContraction ((metric (e).center x)⁻¹)
      (rightSecond G c o y d hBR u V hpositiveR t ht x) (rightSecond G c o y d hBR u V hpositiveR t ht x)=
    IntrinsicFourTensorEnergy.fourContraction ((metric (e).center x)⁻¹)
      (leftSecond G c o y d hBL u U hpositiveL t ht x) (leftSecond G c o y d hBL u U hpositiveL t ht x) := by
  filter_upwards [ae_all_iff.mpr (fun n : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
      ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun b : Fin 4 =>
        actual_principal_overlap_ae G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht n k a b)))),
    GeometricTemporalCurvatureOverlap.overlap_orthogonal G c e hBL hBR hL hR u U V t] with x hc hQ
  have he : rightSecond G c o y d hBR u V hpositiveR t ht x=fun n k a b =>
      CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
        (leftSecond G c o y d hBL u U hpositiveL t ht x n k a b) :=
    funext (fun n => funext (fun k => funext (fun a => funext (fun b => hc n k a b))))
  rw [he]
  exact IntrinsicFourTensorEnergy.fourContraction_conjugate _ _ hQ.1 _ _

local instance tangentCompleteOverlap (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

def localTensor (x : Domain) (C : Four rank)
    (v₁ v₂ v₃ v₄ : TangentSpace I ((chartAt Domain (e).center).symm x)) : MatrixFiber rank :=
  let L := (trivializationAt Domain (TangentSpace I) (e).center).continuousLinearMapAt ℝ
    ((chartAt Domain (e).center).symm x)
  ∑ n : Fin 4,∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
    (L v₁ n*L v₂ k*L v₃ i*L v₄ j) • C n k i j

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem localTensor_eq_fourTensor (x : Domain) (C : Four rank)
    (v₁ v₂ v₃ v₄ : TangentSpace I ((chartAt Domain (e).center).symm x)) :
    localTensor G c o y d x C v₁ v₂ v₃ v₄=
      IntrinsicFourTensorEnergy.fourTensor (trivializationAt Domain (TangentSpace I) (e).center)
        ((chartAt Domain (e).center).symm x) C v₁ v₂ v₃ v₄ := by
  simp only [localTensor,IntrinsicFourTensorEnergy.fourTensor_apply,threeTensor_apply,
    BundleCotangentMetric.tensor_apply,BundleCotangentMetric.form_apply,Finset.smul_sum,smul_smul,mul_assoc]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem localTensor_conjugate (x : Domain) (Q₀ : MatrixFiber rank) (C : Four rank)
    (v₁ v₂ v₃ v₄ : TangentSpace I ((chartAt Domain (e).center).symm x)) :
    localTensor G c o y d x (fun n k i j => CoulombNodeRotation.conjugationL Q₀ (C n k i j)) v₁ v₂ v₃ v₄=
      CoulombNodeRotation.conjugationL Q₀ (localTensor G c o y d x C v₁ v₂ v₃ v₄) := by
  simp only [localTensor,map_sum,map_smul]

include hrL hrR in
theorem actual_intrinsic_tensor_overlap_ae : ∀ᵐ x ∂μ,
    ∀ v₁ v₂ v₃ v₄ : TangentSpace I ((chartAt Domain (e).center).symm x),
    localTensor G c o y d x (rightSecond G c o y d hBR u V hpositiveR t ht x) v₁ v₂ v₃ v₄=
    CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
      (localTensor G c o y d x (leftSecond G c o y d hBL u U hpositiveL t ht x) v₁ v₂ v₃ v₄) := by
  filter_upwards [ae_all_iff.mpr (fun n : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
      ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun b : Fin 4 =>
        actual_principal_overlap_ae G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht n k a b))))] with x hc
  have he : rightSecond G c o y d hBR u V hpositiveR t ht x=fun n k a b =>
      CoulombNodeRotation.conjugationL (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
        (leftSecond G c o y d hBL u U hpositiveL t ht x n k a b) :=
    funext (fun n => funext (fun k => funext (fun a => funext (fun b => hc n k a b))))
  intro v₁ v₂ v₃ v₄
  exact (congrArg (fun C : Four rank => localTensor G c o y d x C v₁ v₂ v₃ v₄) he).trans
    (localTensor_conjugate G c o y d x (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)
      (leftSecond G c o y d hBL u U hpositiveL t ht x) v₁ v₂ v₃ v₄)

theorem actual_metric_contraction_nonneg_ae : ∀ᵐ x ∂μ,
    0≤IntrinsicFourTensorEnergy.fourContraction ((metric (e).center x)⁻¹)
      (leftSecond G c o y d hBL u U hpositiveL t ht x) (leftSecond G c o y d hBL u U hpositiveL t ht x) ∧
    0≤IntrinsicFourTensorEnergy.fourContraction ((metric (e).center x)⁻¹)
      (rightSecond G c o y d hBR u V hpositiveR t ht x) (rightSecond G c o y d hBR u V hpositiveR t ht x) := by
  filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
  have htarget : x∈(chartAt Domain (e).center).target := ((e).left_source ((wL).patch_source hx)).1
  exact ⟨IntrinsicFourTensorEnergy.four_nonneg (e).center htarget _,
    IntrinsicFourTensorEnergy.four_nonneg (e).center htarget _⟩

end PrincipalOverlap

end
end YangMillsUniqueness.Geometry.IntrinsicFourTensorChartTransport
