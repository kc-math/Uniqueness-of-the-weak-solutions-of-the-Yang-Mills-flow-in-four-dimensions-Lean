import YangMillsUniqueness.Analysis.DiscreteRelativeGenerator
import YangMillsUniqueness.Geometry.MatrixRotationLp
import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction
import YangMillsUniqueness.Gauge.TensorCurvatureTransfer

/-!
# Constant proper-group rotations of genuine Coulomb nodes

The same constant rotates the actual weak gauge on the right and
conjugates every connection coefficient and derivative. Full normal
tests, all spatial regularity and the critical norm are retained.
-/

namespace YangMillsUniqueness.Gauge.CoulombNodeRotation
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WithLp
open WeakCoulombAlignment WeakNormalBallTrace DiscreteRelativeGenerator
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

def conjugationL (Q : MatrixFiber rank) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  ((Reuse.realMultiplication (V := MatrixFiber rank)).flip Q).comp
    (Reuse.realMultiplication (MatrixFiber.transpose Q))

@[simp] theorem conjugationL_apply (Q X : MatrixFiber rank) :
    conjugationL Q X=MatrixFiber.transpose Q*X*Q := rfl

theorem norm_conjugationL (G : ClosedMatrixGroup rank) {Q : MatrixFiber rank}
    (hQ : Q∈G.carrier) (X : MatrixFiber rank) : ‖conjugationL Q X‖=‖X‖ := by
  rw [conjugationL_apply,norm_right_mul_orthogonal _ Q (G.orthogonal _ hQ),norm_left_mul_orthogonal]
  simpa only [MatrixFiber.transpose_transpose] using G.orthogonal _ hQ

theorem norm_map_conjugation (G : ClosedMatrixGroup rank) {Q : MatrixFiber rank}
    (hQ : Q∈G.carrier) (a : CoefficientFiber rank) :
    ‖mapCoefficients (conjugationL Q) a‖=‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2,mapCoefficients_apply,norm_conjugationL G hQ]

theorem inner_map_conjugation (Q : MatrixFiber rank) (a b : CoefficientFiber rank) :
    inner ℝ (mapCoefficients (conjugationL Q) a) b =
      inner ℝ a (mapCoefficients (conjugationL (MatrixFiber.transpose Q)) b) := by
  simp only [PiLp.inner_apply,mapCoefficients_apply,conjugationL_apply,MatrixFiber.transpose_transpose]
  apply Finset.sum_congr rfl
  intro i _
  rw [MatrixFiber.inner_mul_right,MatrixFiber.inner_mul_left,MatrixFiber.transpose_transpose,mul_assoc]

theorem weakNormalCoulomb_conjugation {U : Set Domain} {a : Domain → CoefficientFiber rank}
    (ha : WeakNormalCoulomb U a) (Q : MatrixFiber rank) :
    WeakNormalCoulomb U (fun x => mapCoefficients (conjugationL Q) (a x)) := by
  intro ψ Dψ hψ hi
  have hm := hψ.map U (conjugationL (MatrixFiber.transpose Q))
  have he : (fun x => inner ℝ (mapCoefficients (conjugationL Q) (a x)) (Dψ x)) =
      fun x => inner ℝ (a x) (mapCoefficients (conjugationL (MatrixFiber.transpose Q)) (Dψ x)) :=
    funext fun x => inner_map_conjugation Q (a x) (Dψ x)
  rw [he] at hi ⊢
  exact ha _ _ hm hi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem norm_conjugationLp (G : ClosedMatrixGroup rank) {Q : MatrixFiber rank}
    (hQ : Q∈G.carrier) (p : ℝ≥0∞) [Fact (1≤p)] (v : Lp (MatrixFiber rank) p μ) :
    ‖(conjugationL Q).compLpL p μ v‖=‖v‖ := by
  simp only [Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [(conjugationL Q).coeFn_compLpL v] with x hx
  rw [hx,norm_conjugationL G hQ]

theorem norm_coefficientLp (G : ClosedMatrixGroup rank) {Q : MatrixFiber rank}
    (hQ : Q∈G.carrier) (p : ℝ≥0∞) [Fact (1≤p)] (v : Lp (CoefficientFiber rank) p μ) :
    ‖(mapCoefficientsCLM (conjugationL Q)).compLpL p μ v‖=‖v‖ := by
  simp only [Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [(mapCoefficientsCLM (conjugationL Q)).coeFn_compLpL v] with x hx
  rw [hx,mapCoefficientsCLM_apply,norm_map_conjugation G hQ]

variable {c : Domain} {r : ℝ} (G : ClosedMatrixGroup rank) (P : Node G c r)
variable (Q : MatrixFiber rank) (hQ : Q∈G.carrier)
local notation "μₓ" => domainMeasure (ball c r)

def values : Values (rank := rank) c r := fun i => (conjugationL Q).compLpL 2 μₓ (P.connection.values i)
def gradients : Gradients (rank := rank) c r := fun i =>
  (mapCoefficientsCLM (conjugationL Q)).compLpL 2 μₓ (P.connection.gradient i)
def four : Lp (CoefficientFiber rank) 4 μₓ :=
  (mapCoefficientsCLM (conjugationL Q)).compLpL 4 μₓ P.connection.four

theorem values_ae : ∀ᵐ x ∂μₓ, ∀ i, values G P Q i x=conjugationL Q (P.connection.values i x) :=
  ae_all_iff.mpr fun i => (conjugationL Q).coeFn_compLpL (P.connection.values i)

theorem gradients_ae : ∀ᵐ x ∂μₓ, ∀ i j,
    gradients G P Q i x j=conjugationL Q (P.connection.gradient i x j) := by
  filter_upwards [ae_all_iff.mpr (fun i => (mapCoefficientsCLM (conjugationL Q)).coeFn_compLpL (P.connection.gradient i))]
    with x hx
  intro i j
  exact congrArg (fun v : CoefficientFiber rank => v j) (hx i)

theorem four_ae : four G P Q =ᵐ[μₓ] fun x => mapCoefficients (conjugationL Q) (P.connection.four x) :=
  (mapCoefficientsCLM (conjugationL Q)).coeFn_compLpL P.connection.four

theorem weak_gradients (i : Fin 4) : WeakGradient (ball c r) (values G P Q i) (gradients G P Q i) := by
  apply SmoothWeakGradient.weakGradient_congr
    ((P.connection.weak_gradient i).map (ball c r) (conjugationL Q))
  · exact ((conjugationL Q).coeFn_compLpL (P.connection.values i)).symm
  · exact ((mapCoefficientsCLM (conjugationL Q)).coeFn_compLpL (P.connection.gradient i)).symm

theorem field_ae : coefficientField (values G P Q) =ᵐ[μₓ]
    fun x => mapCoefficients (conjugationL Q) (coefficientField P.connection.values x) := by
  filter_upwards [values_ae G P Q] with x hx
  exact PiLp.ext hx

def connection : SmallCoulombClosure.Representative (rank := rank) c r where
  values := values G P Q
  gradient := gradients G P Q
  four := four G P Q
  weak_gradient := weak_gradients G P Q
  four_ae := by
    filter_upwards [four_ae G P Q,P.connection.four_ae,field_ae G P Q] with x hf hp hv
    rw [hf,hp,hv]
  coulomb := WeakCoulombSubtraction.weakNormalCoulomb_congr
    (weakNormalCoulomb_conjugation P.connection.coulomb Q) (field_ae G P Q).symm

theorem connection_two_ae : (connection G P Q).two =ᵐ[μₓ]
    fun x => mapCoefficients (conjugationL Q) (P.connection.two x) := by
  filter_upwards [(connection G P Q).two_ae,field_ae G P Q,P.connection.two_ae] with x ht hv hp
  rw [ht]
  change coefficientField (values G P Q) x=_
  rw [hv,hp]

def gauge : ClosedGroupLogarithmLp.Value (μ := μₓ) G :=
  ⟨MatrixRotationLp.right Q P.gauge.val,by
    filter_upwards [MatrixRotationLp.right_ae Q P.gauge.val,P.gauge.property] with x hx hG
    rw [hx]
    exact G.mul_mem hG hQ⟩

theorem gauge_ae : (gauge G P Q hQ).val =ᵐ[μₓ] fun x => P.gauge.val x*Q :=
  MatrixRotationLp.right_ae Q P.gauge.val

def derivative : Lp (CoefficientFiber rank) 2 μₓ :=
  (mapCoefficientsCLM ((Reuse.realMultiplication (V := MatrixFiber rank)).flip Q)).compLpL 2 μₓ P.derivative

theorem derivative_ae : ∀ᵐ x ∂μₓ, ∀ i, derivative G P Q x i=P.derivative x i*Q := by
  filter_upwards [(mapCoefficientsCLM ((Reuse.realMultiplication (V := MatrixFiber rank)).flip Q)).coeFn_compLpL P.derivative]
    with x hx
  intro i
  exact congrArg (fun v : CoefficientFiber rank => v i) hx

theorem weak_gradient : WeakGradient (ball c r) (gauge G P Q hQ).val (derivative G P Q) := by
  apply SmoothWeakGradient.weakGradient_congr
    (P.weak_gradient.map (ball c r) ((Reuse.realMultiplication (V := MatrixFiber rank)).flip Q))
  · exact (gauge_ae G P Q hQ).symm
  · exact ((mapCoefficientsCLM ((Reuse.realMultiplication (V := MatrixFiber rank)).flip Q)).coeFn_compLpL P.derivative).symm

theorem first_order : ∀ᵐ x ∂μₓ, ∀ i,
    derivative G P Q x i=(gauge G P Q hQ).val x*(connection G P Q).two x i-
      P.physical x i*(gauge G P Q hQ).val x := by
  filter_upwards [derivative_ae G P Q,gauge_ae G P Q hQ,connection_two_ae G P Q,P.derivative_ae] with x hd hs ha hp
  intro i
  rw [hd i,hs,ha,hp i]
  change (P.gauge.val x*P.connection.two x i-P.physical x i*P.gauge.val x)*Q=
    (P.gauge.val x*Q)*(MatrixFiber.transpose Q*P.connection.two x i*Q)-P.physical x i*(P.gauge.val x*Q)
  rw [sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Q (MatrixFiber.transpose Q),G.orthogonal _ hQ,one_mul]

def rotate : Node G c r where
  gauge := gauge G P Q hQ
  physical := P.physical
  connection := connection G P Q
  weak_equation := SmoothWeakGradient.weakGradient_congr (weak_gradient G P Q hQ)
    (EventuallyEq.refl _ _) (by filter_upwards [first_order G P Q hQ] with x hx; exact PiLp.ext hx)
  lie := by
    filter_upwards [four_ae G P Q,P.lie] with x hf hL
    intro i
    change four G P Q x i∈G.lie
    rw [hf]
    simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose,
      mapCoefficients, PiLp.toLp_apply, conjugationL_apply] using
      G.conjugate_mem (G.transpose_mem hQ) (hL i)

@[simp] theorem rotate_physical : (rotate G P Q hQ).physical=P.physical := rfl
theorem rotate_gauge_ae : (rotate G P Q hQ).gauge.val =ᵐ[μₓ] fun x => P.gauge.val x*Q := gauge_ae G P Q hQ
theorem rotate_four_norm : ‖(rotate G P Q hQ).connection.four‖=‖P.connection.four‖ :=
  norm_coefficientLp G hQ 4 P.connection.four

theorem rotate_two_norm : ‖(rotate G P Q hQ).connection.two‖=‖P.connection.two‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [connection_two_ae G P Q] with x hx
  change ‖(connection G P Q).two x‖=‖P.connection.two x‖
  rw [hx,norm_map_conjugation G hQ]

theorem rotate_tensor_norm : ‖(rotate G P Q hQ).connection.tensor‖=‖P.connection.tensor‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖HilbertArrayLp.assemble μₓ 2 (gradients G P Q)‖^2 =
    ‖HilbertArrayLp.assemble μₓ 2 P.connection.gradient‖^2
  simp only [HilbertArrayLp.norm_assemble_two_sq,gradients,norm_coefficientLp G hQ]

theorem rotate_graph_norm : ‖(rotate G P Q hQ).connection.graph‖=‖P.connection.graph‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖toLp 2 ((rotate G P Q hQ).connection.two,(rotate G P Q hQ).connection.tensor)‖^2=
    ‖toLp 2 (P.connection.two,P.connection.tensor)‖^2
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖(rotate G P Q hQ).connection.two‖^2+‖(rotate G P Q hQ).connection.tensor‖^2=
    ‖P.connection.two‖^2+‖P.connection.tensor‖^2
  rw [rotate_two_norm,rotate_tensor_norm]

private theorem conjugation_mul (G : ClosedMatrixGroup rank) (Q : MatrixFiber rank)
    (hQ : Q∈G.carrier) (X Y : MatrixFiber rank) :
    conjugationL Q (X*Y)=conjugationL Q X*conjugationL Q Y := by
  simp only [conjugationL_apply,mul_assoc]
  rw [← mul_assoc Q (MatrixFiber.transpose Q),G.orthogonal _ hQ,one_mul]

private theorem conjugation_bracket (G : ClosedMatrixGroup rank) (Q : MatrixFiber rank)
    (hQ : Q∈G.carrier) (X Y : MatrixFiber rank) :
    ⁅conjugationL Q X,conjugationL Q Y⁆=conjugationL Q ⁅X,Y⁆ := by
  change conjugationL Q X*conjugationL Q Y-conjugationL Q Y*conjugationL Q X=conjugationL Q (X*Y-Y*X)
  rw [← conjugation_mul G Q hQ X Y,← conjugation_mul G Q hQ Y X,map_sub]

theorem rotate_curvature_ae : ∀ᵐ x ∂μₓ, ∀ i j,
    (rotate G P Q hQ).connection.curvature x i j=
      MatrixFiber.transpose Q*P.connection.curvature x i j*Q := by
  filter_upwards [HilbertCurvature.curvature_ae_components (four G P Q) (gradients G P Q),
    HilbertCurvature.curvature_ae_components P.connection.four P.connection.gradient,
    gradients_ae G P Q,four_ae G P Q] with x hr hp hD ha
  intro i j
  change ∀ i j, P.connection.curvature x i j=_ at hp
  change HilbertCurvature.curvature (four G P Q) (gradients G P Q) x i j=_
  rw [hr i j,hD j i,hD i j,ha]
  change conjugationL Q (P.connection.gradient j x i)-conjugationL Q (P.connection.gradient i x j)+
    ⁅conjugationL Q (P.connection.four x i),conjugationL Q (P.connection.four x j)⁆=
      conjugationL Q (P.connection.curvature x i j)
  rw [hp i j,conjugation_bracket G Q hQ,map_add,map_sub]

local instance finite_ball : IsFiniteMeasure μₓ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

def constantGauge : ClosedGroupLogarithmLp.Value (μ := μₓ) G :=
  ⟨(memLp_const Q).toLp (fun _ : Domain => Q),by
    filter_upwards [(memLp_const (p := (2 : ℝ≥0∞)) (μ := μₓ) Q).coeFn_toLp] with x hx
    rw [hx]
    exact hQ⟩

theorem constantGauge_ae : (constantGauge (c := c) (r := r) G Q hQ).val =ᵐ[μₓ] fun _ => Q :=
  (memLp_const Q).coeFn_toLp

theorem rotate_curvature_constant_conjugate :
    (rotate G P Q hQ).connection.curvature=TensorCurvatureTransfer.conjugate
      (constantGauge (c := c) (r := r) G Q hQ).val P.connection.curvature
      ((constantGauge (c := c) (r := r) G Q hQ).property.mono fun _ hx => G.orthogonal _ hx) := by
  apply Lp.ext
  filter_upwards [rotate_curvature_ae G P Q hQ,
    TensorCurvatureTransfer.conjugate_ae (constantGauge (c := c) (r := r) G Q hQ).val P.connection.curvature
      ((constantGauge (c := c) (r := r) G Q hQ).property.mono fun _ hx => G.orthogonal _ hx),
    constantGauge_ae (c := c) (r := r) G Q hQ] with x hc ht hq
  rw [ht,hq]
  exact PiLp.ext fun i => PiLp.ext fun j => hc i j

theorem rotate_curvature_conjugate
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 μₓ)
    (hF : P.connection.curvature=TensorCurvatureTransfer.conjugate P.gauge.val F P.orthogonal.property) :
    (rotate G P Q hQ).connection.curvature=TensorCurvatureTransfer.conjugate
      (rotate G P Q hQ).gauge.val F (rotate G P Q hQ).orthogonal.property := by
  apply Lp.ext
  filter_upwards [rotate_curvature_ae G P Q hQ,
    TensorCurvatureTransfer.conjugate_ae P.gauge.val F P.orthogonal.property,
    TensorCurvatureTransfer.conjugate_ae (rotate G P Q hQ).gauge.val F (rotate G P Q hQ).orthogonal.property,
    rotate_gauge_ae G P Q hQ] with x hc hp ht hs
  rw [ht,hs]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  rw [hc i j,hF,hp]
  simp only [TensorCurvatureTransfer.action_apply,MatrixFiber.transpose_mul,mul_assoc]

end
end YangMillsUniqueness.Gauge.CoulombNodeRotation
