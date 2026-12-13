import YangMillsUniqueness.Geometry.ManifoldVectorDerivative

/-! The actual manifold derivative of a bounded bilinear expression. -/

namespace YangMillsUniqueness.Geometry.ManifoldBilinearDerivative
noncomputable section
open Bundle Manifold Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem apply (B : V →L[ℝ] W →L[ℝ] Z) {s : M → V} {t : M → W} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ,V) s x) (ht : MDifferentiableAt I 𝓘(ℝ,W) t x)
    (v : TangentSpace I x) :
    ManifoldVectorDerivative.derivative (fun y => B (s y) (t y)) x v =
      B (ManifoldVectorDerivative.derivative s x v) (t x) +
        B (s x) (ManifoldVectorDerivative.derivative t x v) := by
  let b := B.isBoundedBilinearMap
  have hb : HasMFDerivAt (𝓘(ℝ,V).prod 𝓘(ℝ,W)) 𝓘(ℝ,Z)
      (fun p : V × W => B p.1 p.2) (s x,t x) (b.deriv (s x,t x)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (b.hasFDerivAt (s x,t x))
  have h := (hb.comp x (hs.hasMFDerivAt.prodMk ht.hasMFDerivAt)).mfderiv
  have he := congrArg (fun L => L v) h
  change ManifoldVectorDerivative.derivative (fun y => B (s y) (t y)) x v =
    b.deriv (s x,t x) (ManifoldVectorDerivative.derivative s x v, ManifoldVectorDerivative.derivative t x v) at he
  rw [IsBoundedBilinearMap.deriv_apply] at he
  exact he.trans (add_comm _ _)

end
end YangMillsUniqueness.Geometry.ManifoldBilinearDerivative
