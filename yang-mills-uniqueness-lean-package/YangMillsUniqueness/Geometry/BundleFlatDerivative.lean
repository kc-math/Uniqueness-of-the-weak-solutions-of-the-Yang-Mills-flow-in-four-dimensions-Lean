import YangMillsUniqueness.Geometry.ManifoldVectorDerivative
import YangMillsUniqueness.Geometry.BundleOneFormCoordinates
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Actual local flat derivatives in smooth bundle frames

The derivative differentiates actual frame coordinates by mfderiv and
returns through the actual inverse frame. Additivity and the Leibniz
identity are derived at each point of the frame domain.
-/

namespace YangMillsUniqueness.Geometry.BundleFlatDerivative
noncomputable section
open Bundle Manifold Set Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]

def Smooth (s : ∀ x, E x) : Prop := ContMDiff I (I.prod 𝓘(ℝ, MatrixFiber rank)) (⊤ : ℕ∞)
  (fun x => (⟨x, s x⟩ : TotalSpace (MatrixFiber rank) E))
def coordinates (s : ∀ x, E x) (x : M) : MatrixFiber rank := e.continuousLinearMapAt ℝ x (s x)
def flat (s : ∀ x, E x) (x : M) : TangentSpace I x →L[ℝ] E x :=
  (e.symmL ℝ x).comp (ManifoldVectorDerivative.derivative (coordinates e s) x)

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem coordinates_smoothAt {s : ∀ x, E x} (hs : Smooth (rank := rank) s) {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I 𝓘(ℝ, MatrixFiber rank) (⊤ : ℕ∞) (coordinates e s) x := by
  have hc := (e.contMDiffAt_iff (IM := I) (IB := I)
    (f := fun y => (⟨y, s y⟩ : TotalSpace (MatrixFiber rank) E)) (x₀ := x)
    (show (⟨x, s x⟩ : TotalSpace (MatrixFiber rank) E) ∈ e.source from
    (Trivialization.mem_source e).mpr hx)).mp
    (hs.contMDiffAt (x := x))
  have he : coordinates e s =ᶠ[𝓝 x] fun y => (e (⟨y, s y⟩ : TotalSpace (MatrixFiber rank) E)).2 := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    simp only [coordinates, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, ite_eq_left hy]
  exact hc.2.congr_of_eventuallyEq he

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem add {s t : ∀ x, E x} (hs : Smooth (rank := rank) s) (ht : Smooth (rank := rank) t) {x : M} (hx : x ∈ e.baseSet) :
    flat e (fun y => s y + t y) x = flat e s x + flat e t x := by
  have he : coordinates e (fun y => s y + t y) = coordinates e s + coordinates e t :=
    funext fun y => map_add (e.continuousLinearMapAt ℝ y) _ _
  have hd : ManifoldVectorDerivative.derivative (coordinates e (fun y => s y + t y)) x =
      ManifoldVectorDerivative.derivative (coordinates e s) x + ManifoldVectorDerivative.derivative (coordinates e t) x :=
    (congrArg (fun q => ManifoldVectorDerivative.derivative q x) he).trans
      (mfderiv_add ((coordinates_smoothAt e hs hx).mdifferentiableAt (by simp))
        ((coordinates_smoothAt e ht hx).mdifferentiableAt (by simp)))
  ext v
  change (e.symmL ℝ x) (ManifoldVectorDerivative.derivative (coordinates e (fun y => s y + t y)) x v) =
    (e.symmL ℝ x) (ManifoldVectorDerivative.derivative (coordinates e s) x v) +
      (e.symmL ℝ x) (ManifoldVectorDerivative.derivative (coordinates e t) x v)
  rw [hd, add_apply, map_add]

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem leibniz {s : ∀ x, E x} (hs : Smooth (rank := rank) s) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ) {x : M} (hx : x ∈ e.baseSet) (v : TangentSpace I x) :
    flat e (fun y => φ y • s y) x v =
      ManifoldVectorDerivative.derivative φ x v • s x + φ x • flat e s x v := by
  have he : coordinates e (fun y => φ y • s y) = fun y => φ y • coordinates e s y :=
    funext fun y => map_smul (e.continuousLinearMapAt ℝ y) _ _
  dsimp only [flat, ContinuousLinearMap.comp_apply]
  rw [he, ManifoldVectorDerivative.smul (hφ.mdifferentiableAt (by simp))
    ((coordinates_smoothAt e hs hx).mdifferentiableAt (by simp)), map_add, map_smul, map_smul]
  rw [coordinates, e.symmL_continuousLinearMapAt hx]

end
end YangMillsUniqueness.Geometry.BundleFlatDerivative
