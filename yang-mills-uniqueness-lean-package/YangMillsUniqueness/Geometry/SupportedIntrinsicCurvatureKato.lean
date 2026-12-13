import YangMillsUniqueness.Spatial.CovariantLocalKato
import YangMillsUniqueness.Spatial.SupportedCurvatureCutoffGNS
import YangMillsUniqueness.Geometry.MetricCurvatureDerivativeHodgeData
import YangMillsUniqueness.Geometry.IntrinsicFourTensorChartTransport

/-! Actual compact intrinsic first-curvature derivatives satisfy the
covariant Kato--Sobolev estimate. The native derivative is the literal
gauge derivative, including the cutoff and all three metric corrections. -/
namespace YangMillsUniqueness.Spatial.SupportedThreeCutoffKato
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment HilbertCurvature CovariantKatoSobolev
open scoped Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
abbrev TripleFiber (rank : ℕ) := PiLp 2 (fun _ : Fin 4 => TensorFiber rank)
variable {rank : ℕ}

def action (a : MatrixFiber rank) (C : TripleFiber rank) : TripleFiber rank :=
  WithLp.toLp 2 (fun n => SupportedCurvatureCutoffGNS.tensorActionBilin a (C n))

theorem norm_action_le (a : MatrixFiber rank) (C : TripleFiber rank) :
    ‖action a C‖ ≤ 2 * ‖a‖ * ‖C‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [action, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply,
    SupportedCurvatureCutoffGNS.tensorActionBilin_apply, mul_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (Reuse.LpCommutator.norm_commutator_le a (C n i j)) 2

private def actionLinear : MatrixFiber rank →ₗ[ℝ] TripleFiber rank →ₗ[ℝ] TripleFiber rank :=
  LinearMap.mk₂ ℝ action
    (by intro a b C; ext n i j; simp only [action, PiLp.toLp_apply,
        SupportedCurvatureCutoffGNS.tensorActionBilin_apply,PiLp.add_apply,Ring.lie_def,add_mul,mul_add]
        abel)
    (by intro r a C; ext n i j; simp only [action, PiLp.toLp_apply,
        SupportedCurvatureCutoffGNS.tensorActionBilin_apply,PiLp.smul_apply,Ring.lie_def,
        Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub])
    (by intro a C D; ext n i j; simp only [action, PiLp.toLp_apply,
        SupportedCurvatureCutoffGNS.tensorActionBilin_apply,PiLp.add_apply,Ring.lie_def,add_mul,mul_add]
        abel)
    (by intro r a C; ext n i j; simp only [action, PiLp.toLp_apply,
        SupportedCurvatureCutoffGNS.tensorActionBilin_apply,PiLp.smul_apply,Ring.lie_def,
        Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub])

def actionBilin : MatrixFiber rank →L[ℝ] TripleFiber rank →L[ℝ] TripleFiber rank :=
  actionLinear.mkContinuous₂ 2 norm_action_le

@[simp] theorem actionBilin_apply (a : MatrixFiber rank) (C : TripleFiber rank) (n i j : Fin 4) :
    actionBilin a C n i j = ⁅a, C n i j⁆ := rfl

theorem inner_action_self (a : MatrixFiber rank) (ha : MatrixFiber.transpose a = -a)
    (C : TripleFiber rank) : inner ℝ C (actionBilin a C) = 0 := by
  simp only [PiLp.inner_apply, actionBilin_apply, inner_commutator_self a _ ha,
    Finset.sum_const_zero]

def projection (n i j : Fin 4) : TripleFiber rank →L[ℝ] MatrixFiber rank :=
  (SupportedCurvatureCutoffGNS.tensorProjection i j).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => TensorFiber rank) n)

def covariantRows (A : MatrixConnection rank) (X : Domain → TripleFiber rank) :=
  rows X (fun x n => actionBilin (A x n))

theorem covariantRows_apply (A : MatrixConnection rank) (X : Domain → TripleFiber rank)
    (hX : ContDiff ℝ 1 X) (x : Domain) (m n i j : Fin 4) :
    covariantRows A X x m n i j = CoordinateCovariant.derivative A (fun y => X y n i j) x m := by
  have hd := ((projection (rank := rank) n i j).hasFDerivAt.comp x
    (hX.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => X y n i j) x = _ at hd
  rw [CoordinateCovariant.derivative, hd]
  rfl

def field (φ : Domain → ℝ) (C : Domain → TripleFiber rank) : Domain → TripleFiber rank :=
  fun x => φ x • C x

theorem field_support (φ : Domain → ℝ) (C : Domain → TripleFiber rank) :
    tsupport (field φ C) ⊆ tsupport φ := tsupport_smul_subset_left φ C

theorem field_smooth {U : Set Domain} (hU : IsOpen U) (φ : Domain → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ U) (C : Domain → TripleFiber rank)
    (hC : ContDiffOn ℝ 1 C U) : ContDiff ℝ 1 (field φ C) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt.smul ((hC x hx).contDiffAt (hU.mem_nhds hx))
  · have hn : x ∉ tsupport φ := fun h => hx (hs h)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with y hy
    rw [field, image_eq_zero_of_notMem_tsupport hy, zero_smul]

variable {U : Set Domain} (hU : IsOpen U) (A : MatrixConnection rank)
  (hA : ∀ n, ContinuousOn (fun x => A x n) U)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
  (hs : tsupport φ ⊆ U) (C : Domain → TripleFiber rank) (hC : ContDiffOn ℝ 1 C U)

def valueFour (W : Set Domain) : Lp (TripleFiber rank) 4 (domainMeasure W) :=
  CovariantLocalKato.valueFour (field φ C) (field_smooth hU φ hφ hs C hC) (hc.smul_right) W

def rowsTwo (W : Set Domain) :
    Lp (PiLp 2 (fun _ : Fin 4 => TripleFiber rank)) 2 (domainMeasure W) :=
  CovariantLocalKato.rowsTwo hU (field φ C) (field_smooth hU φ hφ hs C hC) (hc.smul_right)
    (fun x n => actionBilin (A x n))
    (fun n => actionBilin.continuous.comp_continuousOn (hA n)) ((field_support φ C).trans hs) W

theorem valueFour_ae (W : Set Domain) : valueFour hU φ hφ hc hs C hC W =ᵐ[domainMeasure W] field φ C :=
  CovariantLocalKato.valueFour_ae _ _ _ _

theorem rowsTwo_ae (W : Set Domain) : rowsTwo hU A hA φ hφ hc hs C hC W =ᵐ[domainMeasure W]
    covariantRows A (field φ C) := CovariantLocalKato.rowsTwo_ae _ _ _ _ _ _ _ _

include hU hA hφ hc hs hC in
theorem norm_valueFour_sq_le (G : ClosedMatrixGroup rank) (hLie : ∀ x ∈ U, ∀ n, A x n ∈ G.lie)
    (W : Set Domain) (hW : tsupport φ ⊆ W) :
    ‖valueFour hU φ hφ hc hs C hC W‖ ^ 2 ≤ (scalarConstant : ℝ) ^ 2 *
      ‖rowsTwo hU A hA φ hφ hc hs C hC W‖ ^ 2 :=
  CovariantLocalKato.norm_valueFour_sq_le hU (field φ C) (field_smooth hU φ hφ hs C hC)
    (hc.smul_right) (fun x n => actionBilin (A x n))
    (fun n => actionBilin.continuous.comp_continuousOn (hA n)) ((field_support φ C).trans hs)
    (fun x hx n v => inner_action_self _ (G.lie_skew (hLie x hx n)) v)
    W ((field_support φ C).trans hW)

end
end YangMillsUniqueness.Spatial.SupportedThreeCutoffKato

namespace YangMillsUniqueness.Geometry.SupportedIntrinsicCurvatureKato
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric MetricChristoffelCurvature
open MetricCurvatureDerivativeHodgeData SupportedThreeCutoffKato
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (A : MatrixConnection rank)

def firstField (x : Domain) : TripleFiber rank :=
  WithLp.toLp 2 (fun n => WithLp.toLp 2 (fun i => WithLp.toLp 2
    (fun j => derivativeCurvature (metric p) A x n i j)))

theorem firstField_smoothOn {U : Set Domain} (hU : IsOpen U)
    (hTarget : U ⊆ (chartAt Domain p).target)
    (hA : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) U) :
    ContDiffOn ℝ 1 (firstField p A) U := by
  intro x hx
  have hij (n i j : Fin 4) : ContDiffAt ℝ 1
      (fun y => derivativeCurvature (metric p) A y n i j) x :=
    (field_smoothAt p A (hTarget hx) (fun a => (hA a).contDiffAt (hU.mem_nhds hx)) i j n).of_le (by simp)
  have hi (n i : Fin 4) : ContDiffAt ℝ 1 (fun y => WithLp.toLp 2
      (fun j : Fin 4 => derivativeCurvature (metric p) A y n i j)) x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => MatrixFiber rank)).symm.contDiff.contDiffAt.comp x
      ((contDiffAt_pi (F' := fun _ : Fin 4 => MatrixFiber rank)
        (Φ := fun y : Domain => fun j : Fin 4 => derivativeCurvature (metric p) A y n i j)).mpr (hij n i))
  have hn (n : Fin 4) : ContDiffAt ℝ 1 (fun y => WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2
      (fun j : Fin 4 => derivativeCurvature (metric p) A y n i j))) x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => CoefficientFiber rank)).symm.contDiff.contDiffAt.comp x
      ((contDiffAt_pi (F' := fun _ : Fin 4 => CoefficientFiber rank)
        (Φ := fun y : Domain => fun i : Fin 4 => WithLp.toLp 2
          (fun j : Fin 4 => derivativeCurvature (metric p) A y n i j))).mpr (hi n))
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => TensorFiber rank)).symm.contDiff.contDiffAt.comp x
    ((contDiffAt_pi (F' := fun _ : Fin 4 => TensorFiber rank)
      (Φ := fun y : Domain => fun n : Fin 4 => WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2
        (fun j : Fin 4 => derivativeCurvature (metric p) A y n i j)))).mpr hn)).contDiffWithinAt

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem derivative_cutoff_first (φ : Domain → ℝ) {x : Domain}
    (hφ : DifferentiableAt ℝ φ x)
    (hF : ∀ n i j, DifferentiableAt ℝ (fun y => derivativeCurvature (metric p) A y n i j) x)
    (m n i j : Fin 4) :
    CoordinateCovariant.derivative A (fun y => φ y • derivativeCurvature (metric p) A y n i j) x m =
      φ x • NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m +
        testDerivative φ x m • derivativeCurvature (metric p) A x n i j +
          φ x • IntrinsicFourTensorChartTransport.gammaThree
            (fun l a b => christoffel (metric p) x l a b)
            (derivativeCurvature (metric p) A x) m n i j := by
  rw [NodeIntrinsicCurvatureDerivative.covDerivative_smul A _ _ x hφ (hF n i j)]
  simp only [NodeIntrinsicCurvatureDerivative.secondSource,
    IntrinsicFourTensorChartTransport.gammaThree, IntrinsicFourTensorChartTransport.gammaFirstThree,
    IntrinsicFourTensorChartTransport.gammaSecondThree, IntrinsicFourTensorChartTransport.gammaThirdThree,
    smul_sub, smul_add]
  abel

variable {U : Set Domain} (hU : IsOpen U) (hTarget : U ⊆ (chartAt Domain p).target)
  (hA : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x n) U)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U)

def cutoffFour (W : Set Domain) : Lp (TripleFiber rank) 4 (domainMeasure W) :=
  SupportedThreeCutoffKato.valueFour hU φ hφ hc hs (firstField p A)
    (firstField_smoothOn p A hU hTarget hA) W

def rowsTwo (W : Set Domain) :
    Lp (PiLp 2 (fun _ : Fin 4 => TripleFiber rank)) 2 (domainMeasure W) :=
  SupportedThreeCutoffKato.rowsTwo hU A (fun n => (hA n).continuousOn) φ hφ hc hs (firstField p A)
    (firstField_smoothOn p A hU hTarget hA) W

theorem cutoffFour_ae (W : Set Domain) : cutoffFour p A hU hTarget hA φ hφ hc hs W =ᵐ[domainMeasure W]
    fun x => φ x • firstField p A x := SupportedThreeCutoffKato.valueFour_ae _ _ _ _ _ _ _ _

theorem rowsTwo_components (W : Set Domain) : ∀ᵐ x ∂domainMeasure W, ∀ m n i j,
    rowsTwo p A hU hTarget hA φ hφ hc hs W x m n i j =
      CoordinateCovariant.derivative A (fun y => φ y • derivativeCurvature (metric p) A y n i j) x m := by
  filter_upwards [SupportedThreeCutoffKato.rowsTwo_ae hU A (fun n => (hA n).continuousOn)
    φ hφ hc hs (firstField p A) (firstField_smoothOn p A hU hTarget hA) W] with x hx
  intro m n i j
  rw [show rowsTwo p A hU hTarget hA φ hφ hc hs W x = _ from hx,
    covariantRows_apply A _ (SupportedThreeCutoffKato.field_smooth hU φ hφ hs
      (firstField p A) (firstField_smoothOn p A hU hTarget hA))]
  rfl

def rowSquare (x : Domain) : ℝ := ∑ m : Fin 4, ∑ n : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
  ‖CoordinateCovariant.derivative A (fun y => φ y • derivativeCurvature (metric p) A y n i j) x m‖ ^ 2

theorem rowsTwo_norm_sq_ae (W : Set Domain) :
    (fun x => ‖rowsTwo p A hU hTarget hA φ hφ hc hs W x‖ ^ 2) =ᵐ[domainMeasure W] rowSquare p A φ := by
  filter_upwards [rowsTwo_components p A hU hTarget hA φ hφ hc hs W] with x hx
  simp only [PiLp.norm_sq_eq_of_L2, rowSquare, hx]

include hU hTarget hA hφ hc hs in
theorem rowSquare_integrable (W : Set Domain) : Integrable (rowSquare p A φ) (domainMeasure W) := by
  have hi : Integrable (fun x => ‖rowsTwo p A hU hTarget hA φ hφ hc hs W x‖ ^ 2) (domainMeasure W) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ)
      (rowsTwo p A hU hTarget hA φ hφ hc hs W) (rowsTwo p A hU hTarget hA φ hφ hc hs W)
  exact hi.congr (rowsTwo_norm_sq_ae p A hU hTarget hA φ hφ hc hs W)

theorem norm_rowsTwo_sq (W : Set Domain) :
    ‖rowsTwo p A hU hTarget hA φ hφ hc hs W‖ ^ 2 = ∫ x, rowSquare p A φ x ∂domainMeasure W := by
  rw [HilbertArrayLp.norm_sq_eq_integral]
  exact integral_congr_ae (rowsTwo_norm_sq_ae p A hU hTarget hA φ hφ hc hs W)

theorem norm_cutoffFour_sq_le (G : ClosedMatrixGroup rank) (hLie : ∀ x ∈ U, ∀ n, A x n ∈ G.lie)
    (W : Set Domain) (hW : tsupport φ ⊆ W) :
    ‖cutoffFour p A hU hTarget hA φ hφ hc hs W‖ ^ 2 ≤
      (CovariantKatoSobolev.scalarConstant : ℝ) ^ 2 * (∫ x, rowSquare p A φ x ∂domainMeasure W) := by
  rw [←norm_rowsTwo_sq p A hU hTarget hA φ hφ hc hs W]
  exact SupportedThreeCutoffKato.norm_valueFour_sq_le hU A (fun n => (hA n).continuousOn)
    φ hφ hc hs (firstField p A) (firstField_smoothOn p A hU hTarget hA) G hLie W hW

theorem rowsTwo_second_components {W : Set Domain} (hW : MeasurableSet W) (hWU : W ⊆ U) :
    ∀ᵐ x ∂domainMeasure W, ∀ m n i j,
      rowsTwo p A hU hTarget hA φ hφ hc hs W x m n i j =
        φ x • NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m +
          testDerivative φ x m • derivativeCurvature (metric p) A x n i j +
            φ x • IntrinsicFourTensorChartTransport.gammaThree
              (fun l a b => christoffel (metric p) x l a b)
              (derivativeCurvature (metric p) A x) m n i j := by
  filter_upwards [rowsTwo_components p A hU hTarget hA φ hφ hc hs W, ae_restrict_mem hW] with x hx hw
  intro m n i j
  rw [hx m n i j]
  exact derivative_cutoff_first p A φ (hφ.differentiable (by simp) x)
    (fun n i j => (field_smoothAt p A (hTarget (hWU hw))
      (fun a => (hA a).contDiffAt (hU.mem_nhds (hWU hw))) i j n).differentiableAt (by simp)) m n i j

end
end YangMillsUniqueness.Geometry.SupportedIntrinsicCurvatureKato
