import YangMillsUniqueness.Analysis.BoundedMultiplierLimit
import YangMillsUniqueness.Gauge.ForcedMatrixEstimate

/-!
# Continuous strong L2 curvature under orthogonal gauges

For one actual matrix-valued curvature coefficient, orthogonality supplies
all essential bounds needed by the bounded-multiplier theorem. Conjugation
is an actual L2 class, represented almost everywhere by `Sᵀ F S`, and
preserves its L2 norm. Continuous L2 gauge and curvature paths therefore
produce a continuous transformed coefficient. Uniform convergence on a
compact time space also passes to the transformed coefficients, including
for discontinuous step approximants.

The statements concern actual coefficient multiplication. They do not
identify this expression with distributional curvature of a rough gauged
connection; that weak gauge identity is a separate geometric result.
-/

namespace YangMillsUniqueness.Gauge.ContinuousCurvatureTransfer

noncomputable section
open Geometry MatrixFiber MeasureTheory Filter
open scoped Topology ENNReal
open BoundedMultiplierLimit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The uniform Frobenius bound is a consequence of actual orthogonality.
The constant is the Frobenius norm of the identity, not an operator norm. -/
theorem norm_eq_identity_of_orthogonal (S : MatrixFiber rank)
    (hS : S * transpose S = 1) : ‖S‖ = ‖(1 : MatrixFiber rank)‖ := by
  simpa only [one_mul] using norm_right_mul_orthogonal (1 : MatrixFiber rank) S hS

/-- On a finite-volume spatial domain, a measurable orthogonal matrix field
is an actual L2 field. No separate integrability of the gauge is required. -/
theorem orthogonal_memLp_two [IsFiniteMeasure μ] {S : X → MatrixFiber rank}
    (hS : AEStronglyMeasurable S μ) (horth : ∀ᵐ x ∂μ, S x * transpose (S x) = 1) :
    MemLp S 2 μ := by
  apply MemLp.of_bound hS ‖(1 : MatrixFiber rank)‖
  filter_upwards [horth] with x hx
  exact (norm_eq_identity_of_orthogonal (S x) hx).le

/-- The bounded subtype lift of an orthogonal L2 gauge. -/
def gaugeFactor (S : Lp (MatrixFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * transpose (S x) = 1) :
    BoundedL2 (μ := μ) (E := MatrixFiber rank) ‖(1 : MatrixFiber rank)‖ :=
  ⟨S, hS.mono fun x hx => (norm_eq_identity_of_orthogonal (S x) hx).le⟩

/-- Transposition acts through the actual continuous linear map on L2. -/
def transposeFactor (S : Lp (MatrixFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * transpose (S x) = 1) :
    BoundedL2 (μ := μ) (E := MatrixFiber rank) ‖(1 : MatrixFiber rank)‖ := by
  refine ⟨transposeL.compLpL 2 μ S, ?_⟩
  filter_upwards [transposeL.coeFn_compLpL S, hS] with x hx horth
  rw [hx, transposeL_apply, norm_transpose]
  exact (norm_eq_identity_of_orthogonal (S x) horth).le

/-- The actual transformed curvature coefficient in spatial L2. -/
def curvatureL2 (S F : Lp (MatrixFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * transpose (S x) = 1) : Lp (MatrixFiber rank) 2 μ :=
  sandwichL2 (norm_nonneg (1 : MatrixFiber rank)) (transposeFactor S hS, F, gaugeFactor S hS)

/-- The quotient-level definition has exactly the intended matrix formula. -/
theorem curvatureL2_ae (S F : Lp (MatrixFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * transpose (S x) = 1) :
    curvatureL2 S F hS =ᵐ[μ] fun x => transpose (S x) * F x * S x := by
  filter_upwards [sandwichL2_coeFn (norm_nonneg (1 : MatrixFiber rank))
      (transposeFactor S hS, F, gaugeFactor S hS), transposeL.coeFn_compLpL S] with x hx ht
  change curvatureL2 S F hS x = _ at hx
  change transposeL.compLpL 2 μ S x = transpose (S x) at ht
  simpa only [transposeFactor, gaugeFactor, ht] using hx

/-- Orthogonal conjugation preserves the genuine spatial L2 energy. -/
theorem norm_curvatureL2 (S F : Lp (MatrixFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * transpose (S x) = 1) :
    ‖curvatureL2 S F hS‖ = ‖F‖ := by
  simp only [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [curvatureL2_ae S F hS, hS] with x hx horth
  rw [hx, norm_right_mul_orthogonal _ _ horth]
  exact norm_left_mul_orthogonal _ _ (by simpa only [transpose_transpose] using horth)

/-- Continuous actual L2 gauge and curvature paths give continuous
transformed curvature, without spatial regularity of the gauge. -/
theorem continuous_curvatureL2 {T : Type*} [TopologicalSpace T]
    {S F : T → Lp (MatrixFiber rank) 2 μ}
    (hS : ∀ t, ∀ᵐ x ∂μ, S t x * transpose (S t x) = 1)
    (hSc : Continuous S) (hFc : Continuous F) :
    Continuous (fun t => curvatureL2 (S t) (F t) (hS t)) := by
  have hg : Continuous (fun t => gaugeFactor (S t) (hS t)) :=
    hSc.subtype_mk _
  have ht : Continuous (fun t => transposeFactor (S t) (hS t)) :=
    ((transposeL.compLpL 2 μ).continuous.comp hSc).subtype_mk _
  exact (continuous_sandwichL2 (norm_nonneg (1 : MatrixFiber rank))).comp
    (ht.prodMk (hFc.prodMk hg))

private theorem uniform_subtype_lift {T Y : Type*} [PseudoMetricSpace Y]
    {P : Y → Prop} {f : ℕ → T → Y} {g : T → Y}
    (hf : ∀ n t, P (f n t)) (hg : ∀ t, P (g t))
    (h : TendstoUniformly f g atTop) :
    TendstoUniformly (fun n t => (⟨f n t, hf n t⟩ : {y // P y}))
      (fun t => (⟨g t, hg t⟩ : {y // P y})) atTop := by
  simpa only [Metric.tendstoUniformly_iff, Subtype.dist_eq] using h

/-- Uniform strong L2 convergence of actual orthogonal gauges and curvature
coefficients gives uniform strong L2 convergence of the transformed
coefficients. Approximating paths may be piecewise constant. -/
theorem tendstoUniformly_curvatureL2 {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {S F : ℕ → T → Lp (MatrixFiber rank) 2 μ}
    {S₀ F₀ : T → Lp (MatrixFiber rank) 2 μ}
    (hS : ∀ n t, ∀ᵐ x ∂μ, S n t x * transpose (S n t x) = 1)
    (hS₀ : ∀ t, ∀ᵐ x ∂μ, S₀ t x * transpose (S₀ t x) = 1)
    (hS₀c : Continuous S₀) (hF₀c : Continuous F₀)
    (hSlim : TendstoUniformly S S₀ atTop) (hFlim : TendstoUniformly F F₀ atTop) :
    TendstoUniformly (fun n t => curvatureL2 (S n t) (F n t) (hS n t))
      (fun t => curvatureL2 (S₀ t) (F₀ t) (hS₀ t)) atTop := by
  have hglim : TendstoUniformly (fun n t => gaugeFactor (S n t) (hS n t))
      (fun t => gaugeFactor (S₀ t) (hS₀ t)) atTop :=
    uniform_subtype_lift (f := S) (g := S₀)
      (P := fun q : Lp (MatrixFiber rank) 2 μ => ∀ᵐ x ∂μ, ‖q x‖ ≤ ‖(1 : MatrixFiber rank)‖)
      (fun n t => (gaugeFactor (S n t) (hS n t)).property)
      (fun t => (gaugeFactor (S₀ t) (hS₀ t)).property) hSlim
  have htlim : TendstoUniformly (fun n t => transposeFactor (S n t) (hS n t))
      (fun t => transposeFactor (S₀ t) (hS₀ t)) atTop :=
    uniform_subtype_lift
      (f := fun n t => (transposeL (rank := rank)).compLpL 2 μ (S n t))
      (g := fun t => (transposeL (rank := rank)).compLpL 2 μ (S₀ t))
      (P := fun q : Lp (MatrixFiber rank) 2 μ => ∀ᵐ x ∂μ, ‖q x‖ ≤ ‖(1 : MatrixFiber rank)‖)
      (fun n t => (transposeFactor (S n t) (hS n t)).property)
      (fun t => (transposeFactor (S₀ t) (hS₀ t)).property)
      (((transposeL (rank := rank)).compLpL 2 μ).uniformContinuous.comp_tendstoUniformly hSlim)
  have hgc : Continuous (fun t => gaugeFactor (S₀ t) (hS₀ t)) :=
    hS₀c.subtype_mk _
  have htc : Continuous (fun t => transposeFactor (S₀ t) (hS₀ t)) :=
    ((transposeL.compLpL 2 μ).continuous.comp hS₀c).subtype_mk _
  exact tendstoUniformly_sandwichL2 (norm_nonneg (1 : MatrixFiber rank))
    htc hgc hF₀c htlim hglim hFlim

end
end YangMillsUniqueness.Gauge.ContinuousCurvatureTransfer
