import YangMillsUniqueness.Geometry.ChartMetricGram
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Actual Gram metrics from a Riemannian vector bundle trivialization

The coordinate frame is the actual inverse linear trivialization applied
to the four standard basis vectors. Its Gram matrix is positive definite
on the trivialization domain and continuous along continuous coordinate
maps. This constructs metric data from the actual bundle inner product.
Identification of a manifold volume measure remains a separate theorem.
-/

namespace YangMillsUniqueness.Geometry.BundleCoordinateGram
noncomputable section
open Bundle Set Spatial.WeakCoulombAlignment
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace Domain E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle Domain E] [VectorBundle ℝ Domain E]
  (e : Trivialization Domain (π Domain E)) [e.IsLinear ℝ]

def frame (b : B) (i : Fin 4) : E b := e.symmL ℝ b (EuclideanSpace.single i 1)
def gram (b : B) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.gram ℝ (frame e b)

omit [VectorBundle ℝ Domain E] in
theorem frame_sum (b : B) (u : Domain) :
    e.symmL ℝ b u = ∑ i : Fin 4, u i • frame e b i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u, map_sum]
  simp only [map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, frame]

omit [VectorBundle ℝ Domain E] in
theorem inner_coordinates (b : B) (u v : Domain) :
    inner ℝ (e.symmL ℝ b u) (e.symmL ℝ b v) =
      ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) * gram e b i j := by
  rw [frame_sum e b u, frame_sum e b v]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change v j * (u i * inner ℝ (frame e b i) (frame e b j)) =
    (u i * v j) * inner ℝ (frame e b i) (frame e b j)
  ring

omit [VectorBundle ℝ Domain E] in
theorem gram_change (e' : Trivialization Domain (π Domain E)) [e'.IsLinear ℝ]
    {b : B} (hb : b ∈ e'.baseSet) (i j : Fin 4) :
    gram e b i j = ∑ a : Fin 4, ∑ k : Fin 4,
      ((e'.continuousLinearMapAt ℝ b (frame e b i)) a *
        (e'.continuousLinearMapAt ℝ b (frame e b j)) k) * gram e' b a k := by
  have h := inner_coordinates e' b (e'.continuousLinearMapAt ℝ b (frame e b i))
    (e'.continuousLinearMapAt ℝ b (frame e b j))
  rwa [e'.symmL_continuousLinearMapAt hb, e'.symmL_continuousLinearMapAt hb] at h

omit [VectorBundle ℝ Domain E] in
theorem gram_posDef {b : B} (hb : b ∈ e.baseSet) : (gram e b).PosDef := by
  apply Matrix.posDef_gram_of_linearIndependent
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent.map'
    (e.continuousLinearEquivAt ℝ b hb).symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr (e.continuousLinearEquivAt ℝ b hb).symm.injective)
  have he : (e.continuousLinearEquivAt ℝ b hb).symm.toLinearMap = (e.symmL ℝ b).toLinearMap := by
    apply LinearMap.ext
    intro v
    exact congrFun (e.symm_continuousLinearEquivAt_eq hb) v
  rw [he] at h
  change LinearIndependent ℝ (fun i => e.symmL ℝ b (EuclideanSpace.single i 1))
  simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, frame] using h

omit [VectorBundle ℝ Domain E] in
theorem frame_continuousOn (i : Fin 4) :
    ContinuousOn (fun b => (⟨b, frame e b i⟩ : TotalSpace Domain E)) e.baseSet := by
  have h := e.continuousOn_symm.comp
    (continuousOn_id.prodMk (continuousOn_const (c := EuclideanSpace.single i 1)))
    (fun b hb => ⟨hb, mem_univ _⟩)
  apply h.congr
  intro b hb
  simp only [Function.comp_def, id_eq, frame, e.symmL_apply hb]

variable [IsContinuousRiemannianBundle Domain E]

theorem gram_continuousOn : ContinuousOn (gram e) e.baseSet :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    (frame_continuousOn e i).inner_bundle (frame_continuousOn e j)

def coordinate (b : Domain → B) : ChartMetricGram.GramField := fun x => gram e (b x)

theorem coordinate_continuousOn {b : Domain → B} {U : Set Domain}
    (hb : ContinuousOn b U) (hU : MapsTo b U e.baseSet) : ContinuousOn (coordinate e b) U :=
  (gram_continuousOn e).comp hb hU

omit [IsContinuousRiemannianBundle Domain E] [VectorBundle ℝ Domain E] in
theorem coordinate_posDef {b : Domain → B} {x : Domain} (hx : b x ∈ e.baseSet) :
    (coordinate e b x).PosDef := gram_posDef e hx

omit [IsContinuousRiemannianBundle Domain E] [VectorBundle ℝ Domain E] in
theorem coordinate_density_pos {b : Domain → B} {x : Domain} (hx : b x ∈ e.baseSet) :
    0 < ChartMetricGram.density (coordinate e b) x := ChartMetricGram.density_pos (coordinate_posDef e hx)

theorem coordinate_density_continuousOn {b : Domain → B} {U : Set Domain}
    (hb : ContinuousOn b U) (hU : MapsTo b U e.baseSet) :
    ContinuousOn (ChartMetricGram.density (coordinate e b)) U :=
  Real.continuous_sqrt.comp_continuousOn
    ((continuous_id.matrix_det).comp_continuousOn (coordinate_continuousOn e hb hU))

end
end YangMillsUniqueness.Geometry.BundleCoordinateGram
