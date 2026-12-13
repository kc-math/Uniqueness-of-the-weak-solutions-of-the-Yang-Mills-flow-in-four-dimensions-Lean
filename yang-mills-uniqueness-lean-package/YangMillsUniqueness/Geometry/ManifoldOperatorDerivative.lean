import YangMillsUniqueness.Geometry.ManifoldVectorDerivative

/-! The actual product rule for a varying bounded operator applied to
a fixed-target vector field on the manifold. -/

namespace YangMillsUniqueness.Geometry.ManifoldOperatorDerivative
noncomputable section
open Bundle Manifold Spatial.WeakCoulombAlignment ManifoldTangentMetric ManifoldVectorDerivative
open scoped Bundle ContDiff Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem apply {F : M → V →L[ℝ] W} {q : M → V} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) F x)
    (hq : MDifferentiableAt I 𝓘(ℝ, V) q x) (v : TangentSpace I x) :
    derivative (fun y => F y (q y)) x v =
      derivative F x v (q x) + F x (derivative q x v) := by
  let B := (ContinuousLinearMap.apply ℝ W (E' := V)).isBoundedBilinearMap
  have hb : HasMFDerivAt (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] W)) 𝓘(ℝ, W)
      (fun p : V × (V →L[ℝ] W) => p.2 p.1) (q x, F x) (B.deriv (q x, F x)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (B.hasFDerivAt (q x, F x))
  have h := (hb.comp x (hq.hasMFDerivAt.prodMk hF.hasMFDerivAt)).mfderiv
  have he := congrArg (fun L => L v) h
  change derivative (fun y => F y (q y)) x v =
    B.deriv (q x, F x) (derivative q x v, derivative F x v) at he
  rw [IsBoundedBilinearMap.deriv_apply] at he
  simpa only [B, ContinuousLinearMap.apply_apply, add_comm] using he

end
end YangMillsUniqueness.Geometry.ManifoldOperatorDerivative
