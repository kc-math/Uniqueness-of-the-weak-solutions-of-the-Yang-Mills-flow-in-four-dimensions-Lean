import YangMillsUniqueness.Spatial.GlobalWeakGradientLimit
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The actual complete H1 graph on all Euclidean space

Compact C-infinity tests define continuous L2 constraints on infinite
Euclidean volume. Their kernels construct the closed Hilbert graph of
genuine global weak derivatives. No finite total volume or completeness
of an abstract Sobolev space is assumed.
-/

namespace YangMillsUniqueness.Spatial.GlobalSobolevGraph

noncomputable section
open MeasureTheory Geometry Set Filter WithLp
open WeakCoulombAlignment GlobalWeakGradientLimit
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

abbrev Value (rank : ℕ) := Lp (MatrixFiber rank) 2 (volume : Measure Domain)
abbrev Gradient (rank : ℕ) := Lp (CoefficientFiber rank) 2 (volume : Measure Domain)
abbrev Ambient (rank : ℕ) := WithLp 2 (Value rank × Gradient rank)

structure Test where
  fn : Domain → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) fn
  compact : HasCompactSupport fn

theorem test_memLp (τ : Test) : MemLp τ.fn 2 volume :=
  τ.smooth.continuous.memLp_of_hasCompactSupport τ.compact

theorem derivative_memLp (τ : Test) (i : Fin 4) : MemLp (fun x => testDerivative τ.fn x i) 2 volume :=
  ((τ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (τ.compact.fderiv_apply ℝ (EuclideanSpace.single i 1))

def valueProjection : Ambient rank →L[ℝ] Value rank :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def gradientProjection : Ambient rank →L[ℝ] Gradient rank :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def constraint (τ : Test) (i : Fin 4) : Ambient rank →L[ℝ] MatrixFiber rank :=
  (scalarTest _ (derivative_memLp τ i)).comp valueProjection +
    (scalarTest τ.fn (test_memLp τ)).comp ((projection i).comp gradientProjection)

theorem constraint_apply (τ : Test) (i : Fin 4) (z : Ambient rank) : constraint τ i z =
    (∫ x, testDerivative τ.fn x i • z.fst x) + ∫ x, τ.fn x • z.snd x i := by
  change scalarTest _ _ z.fst + scalarTest τ.fn _ (projection i z.snd) = _
  rw [scalarTest_apply, scalarTest_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [projection_ae i z.snd] with x hx
  rw [hx]

def graph : Submodule ℝ (Ambient rank) := ⨅ (τ : Test) (i : Fin 4), LinearMap.ker (constraint τ i).toLinearMap

theorem mem_graph_iff (z : Ambient rank) : z ∈ graph ↔ WeakGradient univ z.fst z.snd := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ τ i, constraint τ i z=0) ↔ WeakGradient univ z.fst z.snd
  constructor
  · intro hz φ hφ hs _hu i
    let τ : Test := ⟨φ,hφ,hs⟩
    have he := hz τ i
    rw [constraint_apply] at he
    simp only [domainMeasure, Measure.restrict_univ]
    refine ⟨scalarTest_integrable _ (derivative_memLp τ i) z.fst, ?_, eq_neg_of_add_eq_zero_left he⟩
    apply (scalarTest_integrable φ (test_memLp τ) (projection i z.snd)).congr
    filter_upwards [projection_ae i z.snd] with x hx
    rw [hx]
  · intro hz τ i
    rw [constraint_apply]
    have he := (hz τ.fn τ.smooth τ.compact (subset_univ _) i).2.2
    simp only [domainMeasure, Measure.restrict_univ] at he
    exact add_eq_zero_iff_eq_neg.mpr he

theorem graph_isClosed : IsClosed (graph (rank := rank) : Set (Ambient rank)) := by
  simp only [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun τ => isClosed_iInter fun i => ContinuousLinearMap.isClosed_ker (constraint (rank := rank) τ i)

abbrev Space (rank : ℕ) := graph (rank := rank)

instance normedAddCommGroup : NormedAddCommGroup (Space rank) :=
  inferInstanceAs (NormedAddCommGroup (graph (rank := rank)))
instance normedSpace : NormedSpace ℝ (Space rank) :=
  inferInstanceAs (NormedSpace ℝ (graph (rank := rank)))
instance innerProductSpace : InnerProductSpace ℝ (Space rank) :=
  inferInstanceAs (InnerProductSpace ℝ (graph (rank := rank)))

instance completeSpace : CompleteSpace (Space rank) := graph_isClosed.completeSpace_coe

def value : Space rank →L[ℝ] Value rank := valueProjection.comp graph.subtypeL
def gradient : Space rank →L[ℝ] Gradient rank := gradientProjection.comp graph.subtypeL

theorem weak_gradient (z : Space rank) : WeakGradient univ (value z) (gradient z) :=
  (mem_graph_iff z.val).mp z.property

def ofWeakGradient (q : Value rank) (D : Gradient rank) (hw : WeakGradient univ q D) : Space rank :=
  ⟨toLp 2 (q,D), (mem_graph_iff _).mpr hw⟩

@[simp] theorem value_ofWeakGradient (q : Value rank) (D : Gradient rank) (hw : WeakGradient univ q D) :
    value (ofWeakGradient q D hw) = q := rfl
@[simp] theorem gradient_ofWeakGradient (q : Value rank) (D : Gradient rank) (hw : WeakGradient univ q D) :
    gradient (ofWeakGradient q D hw) = D := rfl

theorem inner_eq (z w : Space rank) :
    inner ℝ z w = inner ℝ (value z) (value w) + inner ℝ (gradient z) (gradient w) := by
  exact WithLp.prod_inner_apply z.val w.val

theorem norm_sq (z : Space rank) : ‖z‖^2 = ‖value z‖^2+‖gradient z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_value_le (z : Space rank) : ‖value z‖ ≤ ‖z‖ :=
  WithLp.norm_fst_le (p := 2) (α := Value rank) (β := Gradient rank) z.val

theorem norm_gradient_le (z : Space rank) : ‖gradient z‖ ≤ ‖z‖ :=
  WithLp.norm_snd_le (p := 2) (α := Value rank) (β := Gradient rank) z.val

end
end YangMillsUniqueness.Spatial.GlobalSobolevGraph
