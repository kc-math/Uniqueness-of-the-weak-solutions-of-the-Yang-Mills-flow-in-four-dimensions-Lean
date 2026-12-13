import YangMillsUniqueness.Geometry.SmoothPrincipalCocycle
import YangMillsUniqueness.Geometry.GroupAdjointOperator
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Actual smooth ambient adjoint and Lie-algebra bundles constructed from
the group cocycle. Their topology and smooth vector-bundle structures
come from genuine transition cores. The Lie fiber inclusion is a literal
bundle map respecting the actual local trivializations. -/

namespace YangMillsUniqueness.Geometry.CocycleAdjointBundles
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def ambientCore : VectorBundleCore ℝ M (MatrixFiber rank) ι where
  baseSet := c.baseSet
  isOpen_baseSet := c.open_baseSet
  indexAt := c.indexAt
  mem_baseSet_at := c.mem_baseSet_at
  coordChange i j x := GroupAdjointOperator.ambient (G.mat (c.transition i j x))
  coordChange_self i x hx v := by
    rw [SmoothPrincipalCocycle.transition_self G c i hx,G.mat_one,GroupAdjointOperator.ambient_one]
    rfl
  continuousOn_coordChange i j := GroupAdjointOperator.ambient_smooth.continuous.comp_continuousOn (c.smooth i j).continuousOn
  coordChange_comp i j k x hx v := by
    have he := congrArg (fun T : MatrixFiber rank →L[ℝ] MatrixFiber rank => T v)
      (GroupAdjointOperator.ambient_comp (G.mat (c.transition i j x)) (G.mat (c.transition j k x)))
    rw [← G.mat_mul,← c.cocycle i j k x hx.1.1 hx.1.2 hx.2] at he
    exact he

instance ambientSmooth : (ambientCore G c).IsContMDiff I (⊤ : ℕ∞) where
  contMDiffOn_coordChange i j := GroupAdjointOperator.ambient_smooth.contMDiff.comp_contMDiffOn (c.smooth i j)

instance ambientNorm (x : M) : NormedAddCommGroup ((ambientCore G c).Fiber x) := inferInstanceAs (NormedAddCommGroup (MatrixFiber rank))
instance ambientNormedSpace (x : M) : NormedSpace ℝ ((ambientCore G c).Fiber x) := inferInstanceAs (NormedSpace ℝ (MatrixFiber rank))

def lieCore : VectorBundleCore ℝ M G.lie ι where
  baseSet := c.baseSet
  isOpen_baseSet := c.open_baseSet
  indexAt := c.indexAt
  mem_baseSet_at := c.mem_baseSet_at
  coordChange i j x := GroupAdjointOperator.lie G (G.mat (c.transition i j x))
  coordChange_self i x hx v := by
    rw [SmoothPrincipalCocycle.transition_self G c i hx,G.mat_one,GroupAdjointOperator.lie_one]
    rfl
  continuousOn_coordChange i j := (GroupAdjointOperator.lie_smooth G).continuous.comp_continuousOn (c.smooth i j).continuousOn
  coordChange_comp i j k x hx v := by
    have he := congrArg (fun T : G.lie →L[ℝ] G.lie => T v)
      (GroupAdjointOperator.lie_comp G (G.mat_mem (c.transition i j x)) (G.mat_mem (c.transition j k x)))
    rw [← G.mat_mul,← c.cocycle i j k x hx.1.1 hx.1.2 hx.2] at he
    exact he

instance lieSmooth : (lieCore G c).IsContMDiff I (⊤ : ℕ∞) where
  contMDiffOn_coordChange i j := (GroupAdjointOperator.lie_smooth G).contMDiff.comp_contMDiffOn (c.smooth i j)

instance lieNorm (x : M) : NormedAddCommGroup ((lieCore G c).Fiber x) := inferInstanceAs (NormedAddCommGroup G.lie)
instance lieNormedSpace (x : M) : NormedSpace ℝ ((lieCore G c).Fiber x) := inferInstanceAs (NormedSpace ℝ G.lie)

def embed (x : M) : (lieCore G c).Fiber x →L[ℝ] (ambientCore G c).Fiber x := G.lie.subtypeL

theorem embed_coordinates (i : ι) {x : M} (hx : x ∈ c.baseSet i) (v : (lieCore G c).Fiber x) :
    ((ambientCore G c).localTriv i).continuousLinearMapAt ℝ x (embed G c x v) =
      (((lieCore G c).localTriv i).continuousLinearMapAt ℝ x v : G.lie) := by
  rw [(ambientCore G c).localTriv_continuousLinearMapAt hx,(lieCore G c).localTriv_continuousLinearMapAt hx]
  exact (GroupAdjointOperator.lie_coe G (G.mat_mem (c.transition (c.indexAt x) i x)) v).symm

theorem norm_embed (x : M) (v : (lieCore G c).Fiber x) : ‖embed G c x v‖ = ‖v‖ := rfl

end
end YangMillsUniqueness.Geometry.CocycleAdjointBundles
