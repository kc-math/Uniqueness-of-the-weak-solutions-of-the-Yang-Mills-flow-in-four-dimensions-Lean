import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The closed mean-zero weak Sobolev graph

The space consists of actual L2 matrix fields and L2 coefficient arrays
whose distributional derivative identity holds against every smooth
compactly supported scalar test in the domain. Each identity is the kernel
of a constructed continuous linear map. Consequently the graph is closed
under strong L2 convergence, and its zero-mean subspace is a complete real
Hilbert space with the usual graph norm.

No closedness or completeness of a Sobolev space is assumed. Finiteness of
the domain measure suffices: the test functions and their derivatives are
globally bounded by compact support. Gradient-only renorming, critical L4
embedding, and identification with a manifold Sobolev space remain separate.
-/

namespace YangMillsUniqueness.Spatial.WeakSobolevClosed

noncomputable section
open MeasureTheory WithLp Geometry Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

/-- Smooth compactly supported scalar tests admitted by `WeakGradient`. -/
structure TestFunction where
  fn : Domain → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) fn
  compact : HasCompactSupport fn
  supported : tsupport fn ⊆ U

theorem test_memLp (τ : TestFunction U) : MemLp τ.fn 2 (domainMeasure U) := by
  obtain ⟨R, hR⟩ := τ.compact.exists_bound_of_continuous τ.smooth.continuous
  exact MemLp.of_bound τ.smooth.continuous.aestronglyMeasurable R (Eventually.of_forall hR)

theorem testDerivative_memLp (τ : TestFunction U) (i : Fin 4) :
    MemLp (fun x => testDerivative τ.fn x i) 2 (domainMeasure U) := by
  have hc : Continuous (fun x => testDerivative τ.fn x i) :=
    (τ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (fun x => testDerivative τ.fn x i) :=
    τ.compact.fderiv_apply ℝ (EuclideanSpace.single i 1)
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuous hc
  exact MemLp.of_bound hc.aestronglyMeasurable R (Eventually.of_forall hR)

/-- Bounded L2 pairing with a fixed scalar test, valued in the matrix fibre. -/
def scalarTest (f : Domain → ℝ) (hf : MemLp f 2 (domainMeasure U)) :
    Lp (MatrixFiber rank) 2 (domainMeasure U) →L[ℝ] MatrixFiber rank :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (domainMeasure U) 2 2 (hf.toLp f)

theorem scalarTest_integrable (f : Domain → ℝ) (hf : MemLp f 2 (domainMeasure U))
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) :
    Integrable (fun x => f x • q x) (domainMeasure U) := by
  exact ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1 hf (Lp.memLp q)).integrable (by norm_num)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem scalarTest_apply (f : Domain → ℝ) (hf : MemLp f 2 (domainMeasure U))
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) :
    scalarTest U f hf q = ∫ x, f x • q x ∂domainMeasure U := by
  rw [scalarTest, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx]

/-- The ambient Hilbert space uses the L2 product norm, not the maximum norm. -/
abbrev Ambient := WithLp 2
  (Lp (MatrixFiber rank) 2 (domainMeasure U) × Lp (CoefficientFiber rank) 2 (domainMeasure U))

def valueProjection : Ambient (rank := rank) U →L[ℝ]
    Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def gradientProjection : Ambient (rank := rank) U →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

omit [IsFiniteMeasure (domainMeasure U)] in
@[simp] theorem valueProjection_apply (z : Ambient (rank := rank) U) :
    valueProjection U z = z.fst := rfl
omit [IsFiniteMeasure (domainMeasure U)] in
@[simp] theorem gradientProjection_apply (z : Ambient (rank := rank) U) :
    gradientProjection U z = z.snd := rfl

def coefficientProjection (i : Fin 4) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) →L[ℝ]
      Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => MatrixFiber rank) i).compLpL 2 (domainMeasure U)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem coefficientProjection_ae (i : Fin 4)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    coefficientProjection U i D =ᵐ[domainMeasure U] fun x => D x i :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL D

/-- The distributional derivative identity as one bounded linear constraint. -/
def testConstraint (τ : TestFunction U) (i : Fin 4) :
    Ambient (rank := rank) U →L[ℝ] MatrixFiber rank :=
  (scalarTest U (fun x => testDerivative τ.fn x i) (testDerivative_memLp U τ i)).comp
      (valueProjection U) +
    (scalarTest U τ.fn (test_memLp U τ)).comp
      ((coefficientProjection U i).comp (gradientProjection U))

theorem testConstraint_apply (τ : TestFunction U) (i : Fin 4)
    (z : Ambient (rank := rank) U) :
    testConstraint U τ i z =
      (∫ x, testDerivative τ.fn x i • z.fst x ∂domainMeasure U) +
        ∫ x, τ.fn x • z.snd x i ∂domainMeasure U := by
  simp only [testConstraint, add_apply, ContinuousLinearMap.comp_apply,
    valueProjection_apply, gradientProjection_apply, scalarTest_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [coefficientProjection_ae U i z.snd] with x hx
  rw [hx]

theorem test_gradient_integrable (τ : TestFunction U) (i : Fin 4)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    Integrable (fun x => τ.fn x • D x i) (domainMeasure U) := by
  apply (scalarTest_integrable U τ.fn (test_memLp U τ) (coefficientProjection U i D)).congr
  filter_upwards [coefficientProjection_ae U i D] with x hx
  rw [hx]

/-- The graph is an intersection of actual continuous-linear kernels. -/
def weakGraph : Submodule ℝ (Ambient (rank := rank) U) :=
  ⨅ (τ : TestFunction U) (i : Fin 4), LinearMap.ker (testConstraint U τ i).toLinearMap

theorem mem_weakGraph_iff (z : Ambient (rank := rank) U) :
    z ∈ weakGraph U ↔ WeakGradient U z.fst z.snd := by
  simp only [weakGraph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hz φ hφ hs hu i
    let τ : TestFunction U := ⟨φ, hφ, hs, hu⟩
    refine ⟨scalarTest_integrable U _ (testDerivative_memLp U τ i) z.fst,
      test_gradient_integrable U τ i z.snd, ?_⟩
    have h := hz τ i
    rw [testConstraint_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro hz τ i
    rw [testConstraint_apply]
    exact add_eq_zero_iff_eq_neg.mpr (hz τ.fn τ.smooth τ.compact τ.supported i).2.2

theorem weakGraph_isClosed :
    IsClosed (weakGraph (rank := rank) U : Set (Ambient (rank := rank) U)) := by
  simp only [weakGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun τ => isClosed_iInter fun i =>
    ContinuousLinearMap.isClosed_ker (testConstraint U τ i)

/-- The actual Bochner integral is a continuous linear map on finite-volume L2. -/
def integralValue : Ambient (rank := rank) U →L[ℝ] MatrixFiber rank :=
  (scalarTest U (fun _ => (1 : ℝ)) (memLp_const 1)).comp (valueProjection U)

@[simp] theorem integralValue_apply (z : Ambient (rank := rank) U) :
    integralValue U z = ∫ x, z.fst x ∂domainMeasure U := by
  simp only [integralValue, ContinuousLinearMap.comp_apply, valueProjection_apply,
    scalarTest_apply, one_smul]

/-- The mean-zero weak Sobolev graph, defined without a closure assumption. -/
def meanZeroGraph : Submodule ℝ (Ambient (rank := rank) U) :=
  weakGraph U ⊓ LinearMap.ker (integralValue U).toLinearMap

theorem mem_meanZeroGraph_iff (z : Ambient (rank := rank) U) :
    z ∈ meanZeroGraph U ↔
      WeakGradient U z.fst z.snd ∧ (∫ x, z.fst x ∂domainMeasure U) = 0 := by
  simp only [meanZeroGraph, Submodule.mem_inf, mem_weakGraph_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, integralValue_apply]

theorem meanZeroGraph_isClosed :
    IsClosed (meanZeroGraph (rank := rank) U : Set (Ambient (rank := rank) U)) :=
  (weakGraph_isClosed U).inter (ContinuousLinearMap.isClosed_ker (integralValue U))

/-- Concrete complete Hilbert space of mean-zero L2 functions with L2 weak gradients. -/
abbrev MeanZeroSpace := meanZeroGraph (rank := rank) U

instance meanZeroSpace_normedAddCommGroup : NormedAddCommGroup (MeanZeroSpace (rank := rank) U) :=
  inferInstanceAs (NormedAddCommGroup (meanZeroGraph (rank := rank) U))

instance meanZeroSpace_normedSpace : NormedSpace ℝ (MeanZeroSpace (rank := rank) U) :=
  inferInstanceAs (NormedSpace ℝ (meanZeroGraph (rank := rank) U))

instance meanZeroSpace_innerProductSpace : InnerProductSpace ℝ (MeanZeroSpace (rank := rank) U) :=
  inferInstanceAs (InnerProductSpace ℝ (meanZeroGraph (rank := rank) U))

instance meanZeroSpace_completeSpace : CompleteSpace (MeanZeroSpace (rank := rank) U) :=
  (meanZeroGraph_isClosed U).completeSpace_coe

/-- Membership exposes the actual distributional derivative and zero mean. -/
theorem meanZeroSpace_properties (z : MeanZeroSpace (rank := rank) U) :
    SobolevTest U z.val.fst z.val.snd ∧ spatialMean U z.val.fst = 0 := by
  obtain ⟨hd, hm⟩ := (mem_meanZeroGraph_iff U z.val).mp z.property
  refine ⟨⟨Lp.memLp _, Lp.memLp _, hd⟩, ?_⟩
  simp only [spatialMean, hm, smul_zero]

/-- The concrete graph includes every L2 pair satisfying the displayed
distributional derivative and zero-mean conditions. -/
def ofWeakGradient (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hD : WeakGradient U q D) (hmean : (∫ x, q x ∂domainMeasure U) = 0) :
    MeanZeroSpace (rank := rank) U :=
  ⟨toLp 2 (q, D), (mem_meanZeroGraph_iff U _).mpr ⟨hD, hmean⟩⟩

def value : MeanZeroSpace (rank := rank) U →L[ℝ]
    Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  (valueProjection U).comp (meanZeroGraph U).subtypeL

def gradient : MeanZeroSpace (rank := rank) U →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (gradientProjection U).comp (meanZeroGraph U).subtypeL

@[simp] theorem value_apply (z : MeanZeroSpace (rank := rank) U) : value U z = z.val.fst := rfl
@[simp] theorem gradient_apply (z : MeanZeroSpace (rank := rank) U) :
    gradient U z = z.val.snd := rfl

@[simp] theorem value_ofWeakGradient (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hD : WeakGradient U q D) (hmean : (∫ x, q x ∂domainMeasure U) = 0) :
    value U (ofWeakGradient U q D hD hmean) = q := rfl

@[simp] theorem gradient_ofWeakGradient (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hD : WeakGradient U q D) (hmean : (∫ x, q x ∂domainMeasure U) = 0) :
    gradient U (ofWeakGradient U q D hD hmean) = D := rfl

theorem graph_norm_sq (z : MeanZeroSpace (rank := rank) U) :
    ‖z‖ ^ 2 = ‖value U z‖ ^ 2 + ‖gradient U z‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z.val

/-- Strong L2 convergence preserves the actual weak derivative identity. -/
theorem weakGradient_of_L2_tendsto
    (q : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    {q₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    (hweak : ∀ n, WeakGradient U (q n) (D n))
    (hq : Tendsto q atTop (𝓝 q₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    WeakGradient U q₀ D₀ := by
  have hlim : Tendsto (fun n => (toLp 2 (q n, D n) : Ambient (rank := rank) U))
      atTop (𝓝 (toLp 2 (q₀, D₀))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp (hq.prodMk_nhds hD)
  have hmem : ∀ᶠ n in atTop, (toLp 2 (q n, D n) : Ambient (rank := rank) U) ∈ weakGraph U :=
    Eventually.of_forall fun n => (mem_weakGraph_iff U (toLp 2 (q n, D n))).mpr (hweak n)
  exact (mem_weakGraph_iff U (toLp 2 (q₀, D₀))).mp
    ((weakGraph_isClosed (rank := rank) U).mem_of_tendsto hlim hmem)

/-- The zero spatial mean is preserved along the same actual L2 limits. -/
theorem meanZero_weakGradient_of_L2_tendsto
    (q : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    {q₀ : Lp (MatrixFiber rank) 2 (domainMeasure U)}
    {D₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    (hweak : ∀ n, WeakGradient U (q n) (D n))
    (hmean : ∀ n, (∫ x, q n x ∂domainMeasure U) = 0)
    (hq : Tendsto q atTop (𝓝 q₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    WeakGradient U q₀ D₀ ∧ (∫ x, q₀ x ∂domainMeasure U) = 0 := by
  have hlim : Tendsto (fun n => (toLp 2 (q n, D n) : Ambient (rank := rank) U))
      atTop (𝓝 (toLp 2 (q₀, D₀))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp (hq.prodMk_nhds hD)
  have hmem : ∀ᶠ n in atTop, (toLp 2 (q n, D n) : Ambient (rank := rank) U) ∈ meanZeroGraph U :=
    Eventually.of_forall fun n =>
      (mem_meanZeroGraph_iff U (toLp 2 (q n, D n))).mpr ⟨hweak n, hmean n⟩
  exact (mem_meanZeroGraph_iff U (toLp 2 (q₀, D₀))).mp
    ((meanZeroGraph_isClosed (rank := rank) U).mem_of_tendsto hlim hmem)

end
end YangMillsUniqueness.Spatial.WeakSobolevClosed
