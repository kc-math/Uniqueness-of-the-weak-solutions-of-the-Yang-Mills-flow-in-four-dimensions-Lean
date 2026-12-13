import YangMillsUniqueness.Geometry.NormalizedTwoFormFluxSmallness
import YangMillsUniqueness.Spatial.GlobalSmoothScalarProduct

/-! A genuine globally smooth, uniformly small two-form metric error.
An actual compact bump localizes the actual normalized metric. The full
coefficients equal the physical normalized coefficients on a smaller
ball, with genuine derivatives and constructed global derivative bounds. -/

namespace YangMillsUniqueness.Geometry.NormalizedSmoothTwoFormFlux
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric TwoFormPrincipalPerturbation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p : M} {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall p δ)

def cutoff : ContDiffBump (0 : Domain) where
  rIn := s.radius/4
  rOut := s.radius/2
  rIn_pos := div_pos s.positive (by norm_num)
  rIn_lt_rOut := by linarith [s.positive]

theorem cutoff_support : tsupport (cutoff s)⊆closedBall (0 : Domain) s.radius := by
  rw [(cutoff s).tsupport_eq]
  exact closedBall_subset_closedBall (by dsimp only [cutoff]; linarith [s.positive])

def error (i k j l : Fin 4) (x : Domain) : ℝ :=
  cutoff s x*(NormalizedTwoFormFluxSmallness.coefficient p i k j l x-identityCoefficient i k j l)

def coefficient (i k j l : Fin 4) (x : Domain) : ℝ := identityCoefficient i k j l+error s i k j l x

theorem error_compact (i k j l : Fin 4) : HasCompactSupport (error s i k j l) := (cutoff s).hasCompactSupport.mul_right

theorem norm_error_le (i k j l : Fin 4) (x : Domain) : ‖error s i k j l x‖≤δ := by
  by_cases hx : x∈tsupport (cutoff s)
  · have hb : ‖cutoff s x‖≤1 := by rw [Real.norm_of_nonneg (cutoff s).nonneg]; exact (cutoff s).le_one
    calc
      _ = ‖cutoff s x‖*‖NormalizedTwoFormFluxSmallness.coefficient p i k j l x-identityCoefficient i k j l‖ := norm_mul _ _
      _ ≤ 1*δ := mul_le_mul hb (s.small x (cutoff_support s hx) i k j l) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  · simp only [error,image_eq_zero_of_notMem_tsupport hx,zero_mul,norm_zero]
    exact s.nonneg

theorem norm_identityCoefficient_le (i k j l : Fin 4) : ‖identityCoefficient i k j l‖≤1 := by
  classical
  by_cases hi : i=j <;> by_cases hk : k=l <;> simp [identityCoefficient,hi,hk]

theorem norm_coefficient_le (i k j l : Fin 4) (x : Domain) : ‖coefficient s i k j l x‖≤1+δ :=
  (norm_add_le _ _).trans (add_le_add (norm_identityCoefficient_le i k j l) (norm_error_le s i k j l x))

theorem coefficient_eq {x : Domain} (hx : x∈closedBall (0 : Domain) (s.radius/4)) (i k j l : Fin 4) :
    coefficient s i k j l x=NormalizedTwoFormFluxSmallness.coefficient p i k j l x := by
  have hb : cutoff s x=1 := (cutoff s).one_of_mem_closedBall hx
  simp only [coefficient,error,hb,one_mul]
  ring

theorem coefficient_near {x : Domain} (hx : x∈ball (0 : Domain) (s.radius/4)) (i k j l : Fin 4) :
    coefficient s i k j l =ᶠ[𝓝 x] NormalizedTwoFormFluxSmallness.coefficient p i k j l := by
  have he := (cutoff s).eventuallyEq_one_of_mem_ball hx
  filter_upwards [he] with y hy
  change cutoff s y=1 at hy
  simp only [coefficient,error,hy,one_mul]
  ring

theorem derivative_eq {x : Domain} (hx : x∈ball (0 : Domain) (s.radius/4)) (i k j l m : Fin 4) :
    testDerivative (coefficient s i k j l) x m=
      testDerivative (NormalizedTwoFormFluxSmallness.coefficient p i k j l) x m :=
  congrArg (fun L : Domain →L[ℝ] ℝ => L (EuclideanSpace.single m 1)) (coefficient_near s hx i k j l).fderiv_eq

theorem derivative_error_eq (i k j l m : Fin 4) (x : Domain) :
    testDerivative (coefficient s i k j l) x m=testDerivative (error s i k j l) x m := by
  unfold testDerivative coefficient
  rw [fderiv_const_add]

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem error_smooth (i k j l : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (error s i k j l) := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun x =>
      NormalizedTwoFormFluxSmallness.coefficient p i k j l x-identityCoefficient i k j l)
      (OrthonormalChartCoordinates.chart p).target :=
    (NormalizedTwoFormFluxSmallness.coefficient_smooth (p := p) i k j l).sub contDiffOn_const
  have he := LocalSmoothScalarMultiplier.smooth_smul_on_support (OrthonormalChartCoordinates.chart p).open_target
    (cutoff s).contDiff hf
    ((cutoff_support s).trans s.target)
  change ContDiff ℝ (⊤ : ℕ∞) (fun x => cutoff s x *
    (NormalizedTwoFormFluxSmallness.coefficient p i k j l x - identityCoefficient i k j l))
  simpa only [smul_eq_mul] using he

theorem coefficient_smooth (i k j l : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (coefficient s i k j l) :=
  contDiff_const.add (error_smooth s i k j l)

theorem exists_derivative_bound (i k j l m : Fin 4) :
    ∃ L : ℝ,0≤L ∧ ∀ x,‖testDerivative (coefficient s i k j l) x m‖≤L := by
  have hc : Continuous (fun x => testDerivative (error s i k j l) x m) :=
    ((error_smooth s i k j l).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨L,hL⟩ := hc.bounded_above_of_compact_support ((error_compact s i k j l).fderiv_apply ℝ _)
  refine ⟨L,(norm_nonneg _).trans (hL (0 : Domain)),?_⟩
  intro x
  rw [derivative_error_eq]
  exact hL x

def derivativeBound (i k j l m : Fin 4) : ℝ := Classical.choose (exists_derivative_bound s i k j l m)

theorem derivativeBound_nonneg (i k j l m : Fin 4) : 0≤derivativeBound s i k j l m :=
  (Classical.choose_spec (exists_derivative_bound s i k j l m)).1

theorem norm_derivative_le (i k j l m : Fin 4) (x : Domain) :
    ‖testDerivative (coefficient s i k j l) x m‖≤derivativeBound s i k j l m :=
  (Classical.choose_spec (exists_derivative_bound s i k j l m)).2 x

def scalar (i k j l : Fin 4) : BoundedScalarLpOperator.Data (volume : Measure Domain) where
  value := coefficient s i k j l
  measurable := (coefficient_smooth s i k j l).continuous.aestronglyMeasurable
  bound := 1+δ
  nonneg := by linarith [s.nonneg]
  bounded := Eventually.of_forall (norm_coefficient_le s i k j l)

def derivativeScalar (i k j l m : Fin 4) : BoundedScalarLpOperator.Data (volume : Measure Domain) where
  value := fun x => testDerivative (coefficient s i k j l) x m
  measurable := (((coefficient_smooth s i k j l).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  bound := derivativeBound s i k j l m
  nonneg := derivativeBound_nonneg s i k j l m
  bounded := Eventually.of_forall (norm_derivative_le s i k j l m)

def productData (i k j l : Fin 4) : GlobalSmoothScalarProduct.Data where
  scalar := scalar s i k j l
  smooth := coefficient_smooth s i k j l
  derivative := derivativeScalar s i k j l
  derivative_eq := fun _ _ => rfl

def errorScalar (i k j l : Fin 4) : BoundedScalarLpOperator.Data (volume : Measure Domain) where
  value := error s i k j l
  measurable := (error_smooth s i k j l).continuous.aestronglyMeasurable
  bound := δ
  nonneg := s.nonneg
  bounded := Eventually.of_forall (norm_error_le s i k j l)

def errorOperator (rank : ℕ) (i k j l : Fin 4) :
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ] Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  BoundedScalarLpOperator.operator (errorScalar s i k j l) 2

theorem norm_errorOperator_le (rank : ℕ) (i k j l : Fin 4) : ‖errorOperator s rank i k j l‖≤δ :=
  BoundedScalarLpOperator.norm_operator_le (errorScalar s i k j l) 2

end
end YangMillsUniqueness.Geometry.NormalizedSmoothTwoFormFlux
