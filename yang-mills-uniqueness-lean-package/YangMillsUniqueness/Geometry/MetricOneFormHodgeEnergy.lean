import YangMillsUniqueness.Geometry.MetricOneFormAnnularYoung
import YangMillsUniqueness.Geometry.MetricOneFormBackgroundEstimate
import YangMillsUniqueness.Geometry.MetricOneFormCodifferentialGreen

/-! Actual metric one-form Hodge energy, including the codifferential
term for arbitrary compact one-forms. No Noether constraint is assumed. -/
namespace YangMillsUniqueness.Geometry.MetricOneFormHodgeEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open MetricOneFormCompactGreen MetricOneFormWeitzenbock MetricOneFormAnnularYoung
open MetricCurvatureNoether JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open MetricCodifferentialFluxIdentity
open scoped Bundle Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

theorem tensorPair_sub_left (H : Mat) (S T W : Fin 4 → Fin 4 → MatrixFiber rank) :
    tensorPair H (fun n i => S n i-T n i) W = tensorPair H S W-tensorPair H T W := by
  simp only [tensorPair, onePair, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

theorem tensorPair_transpose_left (H : Mat) (S T : Fin 4 → Fin 4 → MatrixFiber rank) :
    tensorPair H (fun n i => S i n) T = tensorPair H S (fun n i => T i n) := by
  simp only [tensorPair, onePair, Finset.mul_sum]
  rw [sum_two_two]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensorPair_transpose_skew (H : Mat) (S T : Fin 4 → Fin 4 → MatrixFiber rank)
    (hT : ∀ n i, T i n = -T n i) :
    tensorPair H (fun n i => S i n) T = -tensorPair H S T := by
  rw [tensorPair_transpose_left, show (fun n i => T i n) = (fun n i => -T n i) from
    funext (fun n => funext (fun i => hT n i))]
  simp only [tensorPair, onePair, inner_neg_right, mul_neg, Finset.sum_neg_distrib]

theorem tensorPair_alternating (H : Mat) (S : Fin 4 → Fin 4 → MatrixFiber rank) :
    tensorPair H S (fun n i => S n i-S i n) =
      (1/2 : ℝ)*tensorPair H (fun n i => S n i-S i n) (fun n i => S n i-S i n) := by
  have hs (n i : Fin 4) : S i n-S n i = -(S n i-S i n) := by abel
  rw [tensorPair_sub_left, tensorPair_transpose_skew H S _ hs]
  ring

theorem exterior_zero_off {K : Set EuclideanFour} (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (hQK : ∀ i, tsupport (fun y => Q y i) ⊆ K) {x : EuclideanFour}
    (hx : x ∉ K) (n i : Fin 4) : exterior A Q x n i = 0 := by
  have hz (j : Fin 4) : Q x j = 0 := test_zero_off Q hQK hx j
  have hd (j : Fin 4) : fderiv ℝ (fun y => Q y j) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hx (hQK j h))
  simp only [MetricOneFormWeitzenbock.exterior, CoordinateCovariant.derivative, hd, zero_apply,
    hz,Ring.lie_def,mul_zero,zero_mul,add_zero,sub_self]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p : M)

theorem tensorTesting_eq_pair (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (W : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target) :
    tensorTesting p A Q W x = ChartMetricGram.density (metric p) x *
      tensorPair ((metric p x)⁻¹) (fun n i => oneDerivative (metric p) A Q x n i) (W x) := by
  simp only [tensorTesting, metricFluxTensor, MetricCurvatureFluxCoefficients.coefficient,
    inner_sum, real_inner_smul_right, tensorPair, onePair, Finset.mul_sum]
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

def exteriorDensity (A : MatrixConnection rank) (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) : ℝ :=
  (ChartMetricGram.density (metric p) x / 2) * ManifoldIntrinsicEnergy.tensorNormSq p x (exterior A Q x)

theorem tensorTesting_exterior (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target) :
    tensorTesting p A Q (exterior A Q) x = exteriorDensity p A Q x := by
  rw [tensorTesting_eq_pair p A Q _ hx]
  have he : exterior A Q x = fun n i => oneDerivative (metric p) A Q x n i-oneDerivative (metric p) A Q x i n :=
    funext (fun n => funext (fun i => exterior_eq_alternating p A Q x n i))
  rw [he, tensorPair_alternating, tensorPair_eq_normSq]
  unfold exteriorDensity
  rw [he]
  ring

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]

theorem hodge_pair_at (A : MatrixConnection rank) (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target)
    (hA : ∀ i, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y i) x)
    (hQ : ∀ i, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Q y i) x) :
    oneDensity p Q (codifferential (metric p) A (exterior A Q)) x +
      oneDensity p Q (fun y j => CoordinateCovariant.derivative A (oneCodifferential (metric p) A Q) y j) x =
      -oneDensity p Q (roughTrace p A Q) x +
        oneDensity p Q (gaugeAction p A Q) x + oneDensity p Q (backgroundAction p Q) x := by
  have h := congrArg (fun R : Fin 4 → MatrixFiber rank => ChartMetricGram.density (metric p) x *
    (∑ i : Fin 4, ∑ j : Fin 4, (metric p x)⁻¹ i j * inner ℝ (Q x i) (R j)))
      (funext (fun j => hodge_identity p A Q hx hA hQ j))
  simpa only [oneDensity, inner_add_right, inner_neg_right, mul_add, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] using h

section Smooth
variable {U K : Set EuclideanFour} (hU : IsOpen U) (hK : IsCompact K)
  (hKU : K ⊆ U) (hTarget : U ⊆ (chartAt EuclideanFour p).target)
  (A : MatrixConnection rank) (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
  (hA : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
  (hQ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y => Q y i))
  (hQK : ∀ i, tsupport (fun y => Q y i) ⊆ K)

include hU hTarget hA hQ in
theorem codifferential_smoothOn : ContDiffOn ℝ (⊤ : ℕ∞)
    (oneCodifferential (metric p) A Q) U := by
  rw [hU.contDiffOn_iff]
  intro x hx
  exact ContDiffAt.neg (ContDiffAt.sum (fun n _ => ContDiffAt.sum (fun j _ =>
    ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _y hy => (metric_posDef p hy).det_pos.ne') n j).contDiffAt
        ((chartAt EuclideanFour p).open_target.mem_nhds (hTarget hx))).smul
      (oneDerivative_smoothAt p A Q (hTarget hx)
        (fun a => (hA a).contDiffAt (hU.mem_nhds hx)) (fun a => (hQ a).contDiffAt) n j))))

include hU hA hQ in
theorem exterior_smoothOn (n j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y => exterior A Q y n j) U := by
  rw [hU.contDiffOn_iff]
  intro x hx
  exact (covariant_smoothAt A (fun a => (hA a).contDiffAt (hU.mem_nhds hx))
    (fun y => Q y j) (hQ j).contDiffAt n).sub
      (covariant_smoothAt A (fun a => (hA a).contDiffAt (hU.mem_nhds hx))
        (fun y => Q y n) (hQ n).contDiffAt j)

include hU hTarget hA hQ in
theorem gaugeAction_smoothOn (j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y => gaugeAction p A Q y j) U := by
  rw [hU.contDiffOn_iff]
  intro x hx
  exact ContDiffAt.sum (fun n _ => ContDiffAt.sum (fun m _ =>
    ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _y hy => (metric_posDef p hy).det_pos.ne') n m).contDiffAt
        ((chartAt EuclideanFour p).open_target.mem_nhds (hTarget hx))).smul
      (bracket_smoothAt (curvature_smoothAt A
        (fun a => (hA a).contDiffAt (hU.mem_nhds hx)) n j) (hQ m).contDiffAt)))

include hU hTarget hQ in
theorem backgroundAction_smoothOn (j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y => backgroundAction p Q y j) U := by
  rw [hU.contDiffOn_iff]
  intro x hx
  exact ContDiffAt.neg (ContDiffAt.sum (fun n _ => ContDiffAt.sum (fun m _ => ContDiffAt.sum (fun a _ =>
    (((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _y hy => (metric_posDef p hy).det_pos.ne') n m).contDiffAt
        ((chartAt EuclideanFour p).open_target.mem_nhds (hTarget hx))).mul
      ((MetricOneFormBackgroundEstimate.oneCurvature_smooth p n j m a).contDiffAt
        ((chartAt EuclideanFour p).open_target.mem_nhds (hTarget hx)))).smul (hQ a).contDiffAt))))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem oneDensity_eq_weighted_pair (R : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) :
    oneDensity p Q R x = ∑ n : Fin 4, inner ℝ (weightedOne p Q x n) (R x n) := by
  simp only [oneDensity, weightedOne_eq, sum_inner, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_comm

include hU hK hKU hTarget hQ hQK in
theorem oneDensity_smooth_compact (R : EuclideanFour → Fin 4 → MatrixFiber rank)
    (hR : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => R y i) U) :
    ContDiff ℝ (⊤ : ℕ∞) (oneDensity p Q R) ∧ HasCompactSupport (oneDensity p Q R) := by
  apply smooth_compact_of_local_zero hU hK hKU
  · rw [hU.contDiffOn_iff]
    intro x hx
    rw [show oneDensity p Q R = (fun y => ∑ n : Fin 4, inner ℝ (weightedOne p Q y n) (R y n)) from
      funext (oneDensity_eq_weighted_pair p Q R)]
    exact ContDiffAt.sum (fun n _ => (ContDiffAt.sum (fun j _ =>
      ((SmoothMetricFluxCoefficients.coefficient_smooth p n j).contDiffAt
        ((chartAt EuclideanFour p).open_target.mem_nhds (hTarget hx))).smul (hQ j).contDiffAt)).inner ℝ
      ((hR n).contDiffAt (hU.mem_nhds hx)))
  · intro x hx
    simp only [oneDensity, test_zero_off Q hQK hx, inner_zero_left, Finset.sum_const_zero, mul_zero]

include hU hK hKU hTarget hQ hQK in
theorem oneDensity_integrable (R : EuclideanFour → Fin 4 → MatrixFiber rank)
    (hR : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => R y i) U) :
    Integrable (oneDensity p Q R) volume := by
  obtain ⟨hf, hs⟩ := oneDensity_smooth_compact p hU hK hKU hTarget Q hQ hQK R hR
  exact hf.continuous.integrable_of_hasCompactSupport hs

include hKU hTarget hQK in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem tensorTesting_exterior_global (x : EuclideanFour) :
    tensorTesting p A Q (exterior A Q) x = exteriorDensity p A Q x := by
  by_cases hx : x ∈ U
  · exact tensorTesting_exterior p A Q (hTarget hx)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    simp only [tensorTesting, oneDerivative_zero_off _ A Q hQK hxK, inner_zero_left,
      Finset.sum_const_zero, exteriorDensity, ManifoldIntrinsicEnergy.tensorNormSq,
      exterior_zero_off A Q hQK hxK, inner_zero_left, mul_zero, Finset.sum_const_zero]

include hU hK hKU hTarget hA hQ hQK in
theorem exteriorDensity_integrable : Integrable (exteriorDensity p A Q) volume := by
  obtain ⟨hf, hs⟩ := tensorTesting_smooth_compact p hU hK hKU hTarget A Q (exterior A Q)
    hA hQ hQK (exterior_smoothOn hU A Q hA hQ)
  exact (hf.continuous.integrable_of_hasCompactSupport hs).congr
    (Eventually.of_forall (tensorTesting_exterior_global p hKU hTarget A Q hQK))

include hU hTarget hA hQ hQK hKU in
theorem hodge_pair_global (x : EuclideanFour) :
    oneDensity p Q (codifferential (metric p) A (exterior A Q)) x +
      oneDensity p Q (fun y j => CoordinateCovariant.derivative A (oneCodifferential (metric p) A Q) y j) x =
      -oneDensity p Q (roughTrace p A Q) x +
        oneDensity p Q (gaugeAction p A Q) x + oneDensity p Q (backgroundAction p Q) x := by
  by_cases hx : x ∈ U
  · exact hodge_pair_at p A Q (hTarget hx) (fun i => (hA i).contDiffAt (hU.mem_nhds hx))
      (fun i => (hQ i).contDiffAt)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    simp only [oneDensity, test_zero_off Q hQK hxK, inner_zero_left,
      Finset.sum_const_zero, mul_zero, neg_zero, add_zero]


def codifferentialDensity (x : EuclideanFour) : ℝ :=
  ChartMetricGram.density (metric p) x * ‖oneCodifferential (metric p) A Q x‖ ^ 2

include hU hK hKU hTarget hA hQ hQK in
theorem gradientDensity_integrable : Integrable (gradientDensity p A Q) volume := by
  obtain ⟨hf, hs⟩ := tensorTesting_smooth_compact p hU hK hKU hTarget A Q
    (fun y n i => oneDerivative (metric p) A Q y n i) hA hQ hQK
    (gradient_smoothOn p hU hTarget A Q hA (fun i => (hQ i).contDiffOn))
  exact hf.continuous.integrable_of_hasCompactSupport hs

include hU hK hKU hTarget hA hQ hQK in
theorem codifferentialDensity_integrable (hSkew : ∀ x ∈ U, ∀ n, (A x n).transpose = -A x n) :
    Integrable (codifferentialDensity p A Q) volume := by
  have hi := MetricOneFormCodifferentialGreen.scalarCodifferentialTesting_integrable p hU hK hKU hTarget A Q
    (oneCodifferential (metric p) A Q) hA hQ hQK
    (codifferential_smoothOn p hU hTarget A Q hA hQ) hSkew
  change Integrable (fun x => ChartMetricGram.density (metric p) x *
    inner ℝ (oneCodifferential (metric p) A Q x) (oneCodifferential (metric p) A Q x)) volume at hi
  change Integrable (fun x => ChartMetricGram.density (metric p) x * ‖oneCodifferential (metric p) A Q x‖ ^ 2) volume
  simpa only [real_inner_self_eq_norm_sq] using hi

include hU hK hKU hTarget hA hQ hQK in
/-- The genuine compact metric Hodge identity for an arbitrary one-form.
Both the exterior and codifferential energies remain; no Noether equation
or connection smallness is assumed. The exterior uses the ordered half. -/
theorem compact_hodge_energy (hSkew : ∀ x ∈ U, ∀ n, (A x n).transpose = -A x n) :
    (∫ x, gradientDensity p A Q x) =
      (∫ x, exteriorDensity p A Q x) + (∫ x, codifferentialDensity p A Q x) -
        (∫ x, oneDensity p Q (gaugeAction p A Q) x) -
        (∫ x, oneDensity p Q (backgroundAction p Q) x) := by
  let q : EuclideanFour → MatrixFiber rank := oneCodifferential (metric p) A Q
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q U := codifferential_smoothOn p hU hTarget A Q hA hQ
  have hW := exterior_smoothOn hU A Q hA hQ
  have hC := MetricOneFormCodifferentialGreen.codifferentialTesting_integrable p hU hK hKU hTarget
    A Q (exterior A Q) hA hQ hQK hW
  have hS0 := MetricOneFormCodifferentialGreen.scalarTesting_smooth_compact p hU hK hKU hTarget
    A Q q hA hQ hQK hq
  have hS : Integrable (oneDensity p Q (fun y j => CoordinateCovariant.derivative A q y j)) volume :=
    hS0.1.continuous.integrable_of_hasCompactSupport hS0.2
  have hR := roughTesting_integrable p hU hK hKU hTarget A Q Q hA hQ hQK
    (fun i => (hQ i).contDiffOn)
  have hG := oneDensity_integrable p hU hK hKU hTarget Q hQ hQK (gaugeAction p A Q)
    (gaugeAction_smoothOn p hU hTarget A Q hA hQ)
  have hB := oneDensity_integrable p hU hK hKU hTarget Q hQ hQK (backgroundAction p Q)
    (backgroundAction_smoothOn p hU hTarget Q hQ)
  have he := integral_congr_ae (μ := (volume : Measure EuclideanFour)) (Eventually.of_forall (hodge_pair_global p hU hKU hTarget A Q hA hQ hQK))
  have hnR : Integrable (fun x => -oneDensity p Q (roughTrace p A Q) x) volume := hR.neg
  have hnG : Integrable (fun x => -oneDensity p Q (roughTrace p A Q) x +
      oneDensity p Q (gaugeAction p A Q) x) volume := hnR.add hG
  rw [integral_add hC hS, integral_add hnG hB, integral_add hnR hG, integral_neg] at he
  have hc := MetricOneFormCodifferentialGreen.compact_codifferential_green p hU hK hKU hTarget
    A Q (exterior A Q) hA hQ hQK hW hSkew
  rw [show tensorTesting p A Q (exterior A Q) = exteriorDensity p A Q from
    funext (tensorTesting_exterior_global p hKU hTarget A Q hQK)] at hc
  have hs : (∫ x, oneDensity p Q (fun y j => CoordinateCovariant.derivative A q y j) x) =
      ∫ x, codifferentialDensity p A Q x := by
    simpa only [MetricOneFormCodifferentialGreen.scalarTesting,
      MetricOneFormCodifferentialGreen.scalarCodifferentialTesting,
      q, codifferentialDensity, real_inner_self_eq_norm_sq] using
      MetricOneFormCodifferentialGreen.compact_scalar_green p hU hK hKU hTarget A Q q hA hQ hQK hq hSkew
  have hr : (∫ x, oneDensity p Q (roughTrace p A Q) x) = -(∫ x, gradientDensity p A Q x) :=
    compact_rough_green p hU hK hKU hTarget A Q Q hA hQ hQK (fun i => (hQ i).contDiffOn) hSkew
  rw [hc, hs, hr] at he
  linarith

end Smooth

end
end YangMillsUniqueness.Geometry.MetricOneFormHodgeEnergy
