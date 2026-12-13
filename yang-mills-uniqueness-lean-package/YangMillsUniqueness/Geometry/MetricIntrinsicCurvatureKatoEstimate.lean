import YangMillsUniqueness.Geometry.SupportedIntrinsicCurvatureKato
import YangMillsUniqueness.Geometry.MetricCurvatureSecondNormComparison

/-! Genuine critical control of the compact intrinsic first curvature
derivative by the full four-tensor Hessian. The SAME fixed parent metric,
all three Christoffel slots and literal cutoff differential are retained. -/
namespace YangMillsUniqueness.Geometry.MetricIntrinsicCurvatureKatoEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open MetricCurvatureDerivativeHodgeData MetricChristoffelCurvature
open IntrinsicFourTensorChartTransport IntrinsicThreeTensorEnergyTransport IntrinsicFourTensorEnergy
open MetricCurvatureSecondNormComparison
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)

def gammaAllSquare : ℝ := 36864 * (NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s) ^ 2
def secondFactor : ℝ := s.traceBound ^ 4 / s.densityLower
def lowerFactor : ℝ := gammaAllSquare (rank := rank) p s * threeFactor p s

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem gammaAllSquare_nonneg : 0 ≤ gammaAllSquare (rank := rank) p s := by
  unfold gammaAllSquare
  positivity

theorem secondFactor_nonneg : 0 ≤ secondFactor p s :=
  div_nonneg (pow_nonneg s.traceBound_pos.le 4) s.densityLower_pos.le

theorem lowerFactor_nonneg : 0 ≤ lowerFactor (rank := rank) p s :=
  mul_nonneg (gammaAllSquare_nonneg p s) (div_nonneg (pow_nonneg s.traceBound_pos.le 3) s.densityLower_pos.le)

theorem gammaThree_norm_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank) (m n i j : Fin 4) :
    ‖gammaThree (fun l a b => christoffel (metric p) x l a b)
      (derivativeCurvature (metric p) A x) m n i j‖ ≤
        12 * NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s * ‖firstArray p A x‖ := by
  have h1 := gamma_sum_le p s hx A m n (fun l => (l,i,j))
  have h2 := gamma_sum_le p s hx A m i (fun l => (n,l,j))
  have h3 := gamma_sum_le p s hx A m j (fun l => (n,i,l))
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq
    (by ring)

def gammaAllRaw (A : MatrixConnection rank) (x : Domain) : ℝ :=
  rawFour (gammaThree (fun l a b => christoffel (metric p) x l a b) (derivativeCurvature (metric p) A x))

theorem gammaAllRaw_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank) :
    gammaAllRaw p A x ≤ gammaAllSquare (rank := rank) p s * firstRaw p A x := by
  calc
    _ ≤ ∑ m : Fin 4, ∑ n : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        (12 * NodeIntrinsicCriticalSobolev.gammaTotal (rank := rank) s * ‖firstArray p A x‖) ^ 2 :=
      Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (gammaThree_norm_le p s hx A m n i j) 2))))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow, firstArray_norm_sq, gammaAllSquare]
      ring

theorem secondRaw_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank) :
    MetricCurvatureSecondNormComparison.secondRaw p A x ≤ secondFactor p s * secondDensity p A x :=
  MetricCutoffCovariantGradient.invert_lower s.densityLower_pos (pow_pos s.traceBound_pos 4)
    (IntrinsicFourTensorEnergy.parent_weighted_bounds s hx
      (fun m n i j => NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m)).1

theorem rowSquare_le {x : Domain} (hx : x ∈ s.K) (A : MatrixConnection rank)
    (φ : Domain → ℝ) (hφ : DifferentiableAt ℝ φ x)
    (hA : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => A y a) x) :
    SupportedIntrinsicCurvatureKato.rowSquare p A φ x ≤
      3 * secondFactor p s * (φ x ^ 2 * secondDensity p A x) +
        3 * coordinateError p φ A x +
          3 * lowerFactor (rank := rank) p s * (φ x ^ 2 * firstDensity p A x) := by
  have he (m n i j : Fin 4) := SupportedIntrinsicCurvatureKato.derivative_cutoff_first p A φ hφ
    (fun n i j => (field_smoothAt p A (s.compact_target hx) hA i j n).differentiableAt (by simp)) m n i j
  calc
    _ ≤ ∑ m : Fin 4, ∑ n : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      3 * (‖φ x • NodeIntrinsicCurvatureDerivative.secondSource (p := p) A x i j n m‖ ^ 2 +
        ‖testDerivative φ x m • derivativeCurvature (metric p) A x n i j‖ ^ 2 +
          ‖φ x • gammaThree (fun l a b => christoffel (metric p) x l a b)
            (derivativeCurvature (metric p) A x) m n i j‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [he]
      exact MetricCutoffCovariantGradient.norm_three_sq_le _ _ _
    _ = 3 * (φ x ^ 2 * MetricCurvatureSecondNormComparison.secondRaw p A x +
        coordinateError p φ A x + φ x ^ 2 * gammaAllRaw p A x) := by
      rw [←MetricCurvatureSecondNormComparison.sum_coordinateError p φ A x]
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        MetricCurvatureSecondNormComparison.secondRaw,
        gammaAllRaw, rawFour, MetricCurvatureDerivativeHodgeData.field,
        Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ ≤ 3 * (φ x ^ 2 * (secondFactor p s * secondDensity p A x) +
        coordinateError p φ A x + φ x ^ 2 * (gammaAllSquare (rank := rank) p s *
          (threeFactor p s * firstDensity p A x))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add
      · exact add_le_add_left (mul_le_mul_of_nonneg_left (secondRaw_le p s hx A) (sq_nonneg _)) _
      · exact mul_le_mul_of_nonneg_left ((gammaAllRaw_le p s hx A).trans
          (mul_le_mul_of_nonneg_left (firstRaw_le p s hx A) (gammaAllSquare_nonneg p s))) (sq_nonneg _)
    _ = _ := by unfold lowerFactor; ring

variable (A : MatrixConnection rank)
  (hA : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y a) s.U)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ s.U)

include hA hφ hc hs in
theorem integral_rowSquare_le :
    (∫ x, SupportedIntrinsicCurvatureKato.rowSquare p A φ x ∂domainMeasure s.U) ≤
      3 * secondFactor p s * (∫ x, φ x ^ 2 * secondDensity p A x ∂domainMeasure s.U) +
        3 * (∫ x, coordinateError p φ A x ∂domainMeasure s.U) +
          3 * lowerFactor (rank := rank) p s * (∫ x, φ x ^ 2 * firstDensity p A x ∂domainMeasure s.U) := by
  have hR := SupportedIntrinsicCurvatureKato.rowSquare_integrable p A s.open_patch s.patch_target hA
    φ (hφ.of_le (by simp)) hc hs s.U
  have hN := (secondDensity_integrable p s A hA φ hφ hc hs).const_mul (3 * secondFactor p s)
  have hE := (coordinateError_integrable p s A hA φ hφ hc hs).const_mul 3
  have hM := (firstDensity_integrable p s A hA φ hφ hc hs).const_mul (3 * lowerFactor (rank := rank) p s)
  have he : ∀ᵐ x ∂domainMeasure s.U, SupportedIntrinsicCurvatureKato.rowSquare p A φ x ≤
      3 * secondFactor p s * (φ x ^ 2 * secondDensity p A x) +
        3 * coordinateError p φ A x + 3 * lowerFactor (rank := rank) p s * (φ x ^ 2 * firstDensity p A x) := by
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
    exact rowSquare_le p s (s.patch_compact hx) A φ (hφ.differentiable (by simp) x)
      (fun a => (hA a).contDiffAt (s.open_patch.mem_nhds hx))
  have hi := integral_mono_ae hR ((hN.add hE).add hM) he
  have hadd := integral_add (hN.add hE) hM
  have hab := integral_add hN hE
  simp only [Pi.add_apply] at hi hadd hab
  exact hi.trans_eq (by
    rw [hadd, hab, integral_const_mul, integral_const_mul, integral_const_mul])

theorem norm_cutoffFirstFour_sq_le (G : ClosedMatrixGroup rank)
    (hLie : ∀ x ∈ s.U, ∀ n, A x n ∈ G.lie) :
    ‖SupportedIntrinsicCurvatureKato.cutoffFour p A s.open_patch s.patch_target hA
      φ (hφ.of_le (by simp)) hc hs s.U‖ ^ 2 ≤
      (CovariantKatoSobolev.scalarConstant : ℝ) ^ 2 *
        (3 * secondFactor p s * (∫ x, φ x ^ 2 * secondDensity p A x ∂domainMeasure s.U) +
          3 * (∫ x, coordinateError p φ A x ∂domainMeasure s.U) +
            3 * lowerFactor (rank := rank) p s * (∫ x, φ x ^ 2 * firstDensity p A x ∂domainMeasure s.U)) := by
  exact (SupportedIntrinsicCurvatureKato.norm_cutoffFour_sq_le p A s.open_patch s.patch_target hA
    φ (hφ.of_le (by simp)) hc hs G hLie s.U hs).trans
      (mul_le_mul_of_nonneg_left (integral_rowSquare_le p s A hA φ hφ hc hs) (sq_nonneg _))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem parent_constants_subpatch {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ s.U) :
    gammaAllSquare (rank := rank) p (MetricPatchSubdomain.patch s hW hWU) = gammaAllSquare (rank := rank) p s ∧
      secondFactor p (MetricPatchSubdomain.patch s hW hWU) = secondFactor p s ∧
        lowerFactor (rank := rank) p (MetricPatchSubdomain.patch s hW hWU) = lowerFactor (rank := rank) p s :=
  ⟨rfl, rfl, rfl⟩

end
end YangMillsUniqueness.Geometry.MetricIntrinsicCurvatureKatoEstimate
