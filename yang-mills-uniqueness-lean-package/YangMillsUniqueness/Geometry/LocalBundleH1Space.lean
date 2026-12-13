import YangMillsUniqueness.Geometry.IntrinsicH1Space
import YangMillsUniqueness.Geometry.BundleOneFormCoordinates

/-!
# Local bundle Sobolev one-forms are actual complete weak graph classes

Every graph element reconstructs a genuine tangent-to-bundle one-form.
Its extracted coefficients have precisely the original weak derivatives.
Equality of reconstructed sections almost everywhere identifies the graph
elements, so no unobservable derivative data remain in the space.

The coordinate frame is fixed. Comparing its Frobenius coefficient energy
with a separately supplied target-fiber metric additionally needs the
target trivialization to be isometric (as for orthogonal adjoint frames).
-/

namespace YangMillsUniqueness.Geometry.LocalBundleH1Space
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [e.IsLinear ℝ]
  {p : M} (s : Patch p)

def representative (z : OneFormH1Space.Space (rank := rank) s.U) (x : M) : TangentSpace I x →L[ℝ] E x :=
  BundleOneFormCoordinates.lift e p (fun y i => OneFormH1Space.value s.U z y i) x

variable (hE : MapsTo (chartAt Domain p).symm s.U e.baseSet)

include hE in
theorem coefficients_representative (z : OneFormH1Space.Space (rank := rank) s.U) {y : Domain}
    (hy : y ∈ s.U) (i : Fin 4) : BundleOneFormCoordinates.coefficients e p (representative e s z) y i =
      OneFormH1Space.value s.U z y i :=
  BundleOneFormCoordinates.coefficients_lift e p _ (s.patch_target hy) (hE hy) i

include hE in
theorem weakGradient_coefficients (z : OneFormH1Space.Space (rank := rank) s.U) (i : Fin 4) :
    WeakGradient s.U (fun y => BundleOneFormCoordinates.coefficients e p (representative e s z) y i)
      (OneFormH1Space.row s.U i (OneFormH1Space.derivative s.U z)) := by
  apply SmoothWeakGradient.weakGradient_congr (OneFormH1Space.weakGradient s.U z i) _ (EventuallyEq.refl _ _)
  filter_upwards [WeakSobolevClosed.coefficientProjection_ae s.U i (OneFormH1Space.value s.U z),
    ae_restrict_mem s.open_patch.measurableSet] with y hp hy
  rw [hp, coefficients_representative e s hE z hy i]

include hE in
theorem representative_ae_injective {z w : OneFormH1Space.Space (rank := rank) s.U}
    (heq : ∀ᵐ y ∂domainMeasure s.U,
      representative e s z ((chartAt Domain p).symm y) = representative e s w ((chartAt Domain p).symm y)) : z = w := by
  apply OneFormH1Space.value_injective s.U s.open_patch
  apply Lp.ext
  filter_upwards [heq, ae_restrict_mem s.open_patch.measurableSet] with y he hy
  apply PiLp.ext
  intro i
  rw [← coefficients_representative e s hE z hy i, ← coefficients_representative e s hE w hy i]
  dsimp only [BundleOneFormCoordinates.coefficients]
  rw [he]

end
end YangMillsUniqueness.Geometry.LocalBundleH1Space
