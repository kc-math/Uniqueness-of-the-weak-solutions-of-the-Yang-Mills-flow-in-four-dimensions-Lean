import YangMillsUniqueness.Geometry.MetricOneFormCompactGreen

/-! The actual metric codifferential is the adjoint of the full covariant
first derivative against compact matrix-valued one-form tests. The input
two-tensor need not be skew. All integrabilities are constructed. -/
namespace YangMillsUniqueness.Geometry.MetricOneFormCodifferentialGreen
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open MetricOneFormCompactGreen MetricOneFormWeitzenbock
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open MetricCodifferentialFluxIdentity
open scoped Bundle Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  (p : M)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem tracedTesting_eq_neg_codifferential (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (W : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target) :
    tracedTesting p A Q W x = -oneDensity p Q (codifferential (metric p) A W) x := by
  simp only [tracedTesting, oneDensity, codifferential, inner_neg_right, inner_sum,
    real_inner_smul_right, MetricCurvatureFluxCoefficients.coefficient,
    Finset.mul_sum, Finset.sum_neg_distrib, mul_neg, neg_neg]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_first_last_three]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [MetricOneFormFluxCoefficients.inverse_symmetric p hx m n,
    MetricOneFormFluxCoefficients.inverse_symmetric p hx j i]
  ring

section Compact
variable {U K : Set EuclideanFour} (hU : IsOpen U) (hK : IsCompact K)
  (hKU : K ⊆ U) (hTarget : U ⊆ (chartAt EuclideanFour p).target)
  (A : MatrixConnection rank) (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
  (W : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
  (hA : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
  (hQ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y => Q y i))
  (hQK : ∀ i, tsupport (fun y => Q y i) ⊆ K)
  (hW : ∀ i k, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => W y i k) U)

include hKU hTarget hQK in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem codifferentialTesting_eq (x : EuclideanFour) :
    oneDensity p Q (codifferential (metric p) A W) x = -tracedTesting p A Q W x := by
  by_cases hx : x ∈ U
  · exact (neg_eq_iff_eq_neg.mpr (tracedTesting_eq_neg_codifferential p A Q W (hTarget hx))).symm
  · have hxK : x ∉ K := fun h => hx (hKU h)
    simp only [oneDensity, tracedTesting, test_zero_off Q hQK hxK,
      inner_zero_left, Finset.sum_const_zero, mul_zero, neg_zero]

include hU hK hKU hTarget hA hQ hQK hW in
theorem codifferentialTesting_integrable :
    Integrable (oneDensity p Q (codifferential (metric p) A W)) volume := by
  obtain ⟨hf, hs⟩ := tracedTesting_smooth_compact p hU hK hKU hTarget A Q W hA hQ hQK hW
  exact (hf.continuous.integrable_of_hasCompactSupport hs).neg.congr
    (Eventually.of_forall (fun x => (codifferentialTesting_eq p hKU hTarget A Q W hQK x).symm))

include hU hK hKU hTarget hA hQ hQK hW in
theorem compact_codifferential_green (hSkew : ∀ x ∈ U, ∀ n, (A x n).transpose = -A x n) :
    (∫ x, oneDensity p Q (codifferential (metric p) A W) x) =
      ∫ x, tensorTesting p A Q W x := by
  rw [show oneDensity p Q (codifferential (metric p) A W) =
    fun x => -tracedTesting p A Q W x from funext (codifferentialTesting_eq p hKU hTarget A Q W hQK),
    integral_neg, compact_green p hU hK hKU hTarget A Q W hA hQ hQK hW hSkew, neg_neg]

end Compact
section Scalar
open MetricCurvatureNoether CoordinateCovariant

def scalarFlux (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (q : EuclideanFour → MatrixFiber rank) (x : EuclideanFour) (n : Fin 4) : ℝ :=
  inner ℝ (weightedOne p Q x n) (q x)

def scalarTesting (A : MatrixConnection rank) (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    (q : EuclideanFour → MatrixFiber rank) : EuclideanFour → ℝ :=
  oneDensity p Q (fun x n => derivative A q x n)

def scalarCodifferentialTesting (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank) (q : EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) : ℝ :=
  ChartMetricGram.density (metric p) x * inner ℝ (oneCodifferential (metric p) A Q x) (q x)

theorem weightedOne_smoothAt (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
    {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target)
    (hQ : ∀ j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Q y j) x) (n : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => weightedOne p Q y n) x :=
  ContDiffAt.sum (fun j _ => ((SmoothMetricFluxCoefficients.coefficient_smooth p n j).contDiffAt
    ((chartAt EuclideanFour p).open_target.mem_nhds hx)).smul (hQ j))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem weightedOne_pair (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank) (q : EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) :
    (∑ n : Fin 4, inner ℝ (weightedOne p Q x n) (derivative A q x n)) = scalarTesting p A Q q x := by
  simp only [weightedOne_eq, sum_inner, real_inner_smul_left, scalarTesting, oneDensity,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem scalarFlux_divergence (A : MatrixConnection rank)
    (Q : EuclideanFour → Fin 4 → MatrixFiber rank) (q : EuclideanFour → MatrixFiber rank)
    {x : EuclideanFour} (hx : x ∈ (chartAt EuclideanFour p).target)
    (hQ : ∀ j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Q y j) x)
    (hq : ContDiffAt ℝ (⊤ : ℕ∞) q x) (hSkew : ∀ n, (A x n).transpose = -A x n) :
    (∑ n : Fin 4, testDerivative (fun y => scalarFlux p Q q y n) x n) =
      scalarTesting p A Q q x - scalarCodifferentialTesting p A Q q x := by
  simp_rw [scalarFlux, derivative_inner A _ _
    ((weightedOne_smoothAt p Q hx hQ _).differentiableAt (by simp))
    (hq.differentiableAt (by simp)) _ (hSkew _)]
  rw [Finset.sum_add_distrib, ← sum_inner, weightedOne_divergence p A Q hx
    (fun j => (hQ j).differentiableAt (by simp)), weightedOne_pair]
  simp only [real_inner_smul_left, neg_mul, scalarCodifferentialTesting]
  ring

variable {U K : Set EuclideanFour} (hU : IsOpen U) (hK : IsCompact K)
  (hKU : K ⊆ U) (hTarget : U ⊆ (chartAt EuclideanFour p).target)
  (A : MatrixConnection rank) (Q : EuclideanFour → Fin 4 → MatrixFiber rank)
  (q : EuclideanFour → MatrixFiber rank)
  (hA : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
  (hQ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y => Q y i))
  (hQK : ∀ i, tsupport (fun y => Q y i) ⊆ K)
  (hq : ContDiffOn ℝ (⊤ : ℕ∞) q U)

include hK hQK in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem scalarFlux_support (n : Fin 4) : tsupport (fun y => scalarFlux p Q q y n) ⊆ K := by
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (by simp only [scalarFlux, weightedOne, test_zero_off Q hQK hn,
    smul_zero, Finset.sum_const_zero, inner_zero_left])

include hU hK hKU hTarget hQ hQK hq in
theorem scalarFlux_smooth_compact (n : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => scalarFlux p Q q y n) ∧
      HasCompactSupport (fun y => scalarFlux p Q q y n) := by
  apply smooth_compact_of_local_zero hU hK hKU
  · rw [hU.contDiffOn_iff]
    intro x hx
    exact (weightedOne_smoothAt p Q (hTarget hx) (fun j => (hQ j).contDiffAt) n).inner ℝ
      ((hq).contDiffAt (hU.mem_nhds hx))
  · intro x hx
    simp only [scalarFlux, weightedOne, test_zero_off Q hQK hx,
      smul_zero, Finset.sum_const_zero, inner_zero_left]

include hU hK hKU hTarget hA hQ hQK hq in
theorem scalarTesting_smooth_compact :
    ContDiff ℝ (⊤ : ℕ∞) (scalarTesting p A Q q) ∧ HasCompactSupport (scalarTesting p A Q q) := by
  apply smooth_compact_of_local_zero hU hK hKU
  · rw [hU.contDiffOn_iff]
    intro x hx
    have he : scalarTesting p A Q q = fun y => ∑ n : Fin 4,
        inner ℝ (weightedOne p Q y n) (derivative A q y n) :=
      funext (fun y => (weightedOne_pair p A Q q y).symm)
    rw [he]
    exact ContDiffAt.sum (fun n _ => (weightedOne_smoothAt p Q (hTarget hx)
      (fun j => (hQ j).contDiffAt) n).inner ℝ
      (covariant_smoothAt A (fun a => (hA a).contDiffAt (hU.mem_nhds hx)) q
        (hq.contDiffAt (hU.mem_nhds hx)) n))
  · intro x hx
    simp only [scalarTesting, oneDensity, test_zero_off Q hQK hx,
      inner_zero_left, Finset.sum_const_zero, mul_zero]

include hQK in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem scalarCodifferentialTesting_zero_off {x : EuclideanFour} (hx : x ∉ K) :
    scalarCodifferentialTesting p A Q q x = 0 := by
  simp only [scalarCodifferentialTesting, oneCodifferential,
    oneDerivative_zero_off _ A Q hQK hx, smul_zero, Finset.sum_const_zero,
    neg_zero, inner_zero_left, mul_zero]

include hU hK hKU hTarget hQ hQK hq in
theorem scalarFlux_derivative_integrable (n : Fin 4) :
    Integrable (fun x => testDerivative (fun y => scalarFlux p Q q y n) x n) volume := by
  obtain ⟨hf, hs⟩ := scalarFlux_smooth_compact p hU hK hKU hTarget Q q hQ hQK hq n
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ _)

include hU hK hKU hTarget hQ hQK hq in
theorem scalarFlux_divergence_global (hSkew : ∀ x ∈ U, ∀ n, (A x n).transpose = -A x n)
    (x : EuclideanFour) :
    (∑ n : Fin 4, testDerivative (fun y => scalarFlux p Q q y n) x n) =
      scalarTesting p A Q q x - scalarCodifferentialTesting p A Q q x := by
  by_cases hx : x ∈ U
  · exact scalarFlux_divergence p A Q q (hTarget hx) (fun j => (hQ j).contDiffAt)
      (hq.contDiffAt (hU.mem_nhds hx)) (hSkew x hx)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    have hn (n : Fin 4) : x ∉ tsupport (fun y => scalarFlux p Q q y n) :=
      fun h => hxK (scalarFlux_support p hK Q q hQK n h)
    simp only [testDerivative, fderiv_of_notMem_tsupport ℝ (hn _), zero_apply,
      Finset.sum_const_zero, scalarTesting, oneDensity, test_zero_off Q hQK hxK,
      inner_zero_left, Finset.sum_const_zero, mul_zero,
      scalarCodifferentialTesting_zero_off p A Q q hQK hxK, sub_zero]

include hU hK hKU hTarget hA hQ hQK hq in
theorem scalarCodifferentialTesting_integrable (hSkew : ∀ x ∈ U, ∀ n, (A x n).transpose = -A x n) :
    Integrable (scalarCodifferentialTesting p A Q q) volume := by
  obtain ⟨hf, hs⟩ := scalarTesting_smooth_compact p hU hK hKU hTarget A Q q hA hQ hQK hq
  have hi : Integrable (fun x => ∑ n : Fin 4, testDerivative (fun y => scalarFlux p Q q y n) x n) volume :=
    integrable_finsetSum _ (fun n _ => scalarFlux_derivative_integrable p hU hK hKU hTarget Q q hQ hQK hq n)
  apply (hf.continuous.integrable_of_hasCompactSupport hs).sub hi |>.congr
  filter_upwards [] with x
  change scalarTesting p A Q q x - (∑ n : Fin 4, testDerivative (fun y => scalarFlux p Q q y n) x n) = _
  rw [scalarFlux_divergence_global p hU hK hKU hTarget A Q q hQ hQK hq hSkew]
  ring

include hU hK hKU hTarget hA hQ hQK hq in
theorem compact_scalar_green (hSkew : ∀ x ∈ U, ∀ n, (A x n).transpose = -A x n) :
    (∫ x, scalarTesting p A Q q x) = ∫ x, scalarCodifferentialTesting p A Q q x := by
  have hi := scalarCodifferentialTesting_integrable p hU hK hKU hTarget A Q q hA hQ hQK hq hSkew
  obtain ⟨hf, hs⟩ := scalarTesting_smooth_compact p hU hK hKU hTarget A Q q hA hQ hQK hq
  have hz : (∫ x, ∑ n : Fin 4, testDerivative (fun y => scalarFlux p Q q y n) x n) = 0 := by
    rw [integral_finsetSum _ (fun n _ => scalarFlux_derivative_integrable p hU hK hKU hTarget Q q hQ hQK hq n)]
    simp only [integral_testDerivative_zero
      (scalarFlux_smooth_compact p hU hK hKU hTarget Q q hQ hQK hq _).1
      (scalarFlux_smooth_compact p hU hK hKU hTarget Q q hQ hQK hq _).2,
      Finset.sum_const_zero]
  have he : (0 : ℝ) = (∫ x, scalarTesting p A Q q x) - ∫ x, scalarCodifferentialTesting p A Q q x := by
    rw [← integral_sub (hf.continuous.integrable_of_hasCompactSupport hs) hi, ← hz]
    exact integral_congr_ae (Eventually.of_forall (scalarFlux_divergence_global p hU hK hKU hTarget A Q q hQ hQK hq hSkew))
  linarith
end Scalar

end
end YangMillsUniqueness.Geometry.MetricOneFormCodifferentialGreen
